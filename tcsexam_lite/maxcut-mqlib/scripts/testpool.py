#!/usr/bin/env python3
"""Shared test pool (test threads) for the solver track (maxcut). Operator side.

- Test threads: config "testpool"."pairs" = [[cpu, sibling_cpu], ...]; every lane thread runs ONE public instance at a time in its
  own container (1 CPU, memory cap, no network) via scripts/test_run.py, which uses the task's own run_solver and
  verify_cut. No lane is ever shared by two runs.
- Pair jobs (challenge / final): the challenger and the champion run the same instance at the same time on the two
  threads of one physical core, so both see the same contention.
- Single jobs (lab): one thread each. Placed on a half-used pair first, so whole pairs stay free for pair jobs.
- Policy (work-conserving, no preemption; a cancelled job's containers are killed at once):
    1. final pair jobs (the final window, config challenge.final_window_s) first; while a final job waits, no lab job
       starts (so the threads lab jobs hold drain into whole pairs for the final head-to-head);
    2. challenge pair jobs, round-robin over challenges, at most cfg max_pairs_per_challenge in flight each; while any
       lab work is waiting, challenges together leave cfg lab_reserved_threads threads for lab; and while a challenge
       job that may start now waits, lab jobs already holding lab_reserved_threads threads take no more (so the
       pairs they hold drain into whole pairs);
    3. lab single jobs, fair share: the owner with the fewest running lab threads goes first; at most
       max_lab_threads_per_agent each while others wait.
- Candidate images: a base image (dev image with /app, except /app/instances, owned by uid 65534; made once), then
  the candidate's app files are copied over /app, only those copied paths are chowned to 65534, and the task's own
  build_solver runs as uid 65534 (scripts/build_run.py); `docker commit` -> <tag>-cand:<key> (key = hash of the app
  tree). Every test run also runs as uid 65534. So a candidate (its build.sh or solver) can write /app and /tmp only:
  it cannot change the official runner (/opt/maxcut), the validator (/usr/local/bin/mc_check) or python.
  Builds run on the infra CPUs, at most cfg build_parallel at once.
- Integration: a run thread watches its job's
  cancel flag and kills its own container (a cancel that came before the container existed is not lost); unreadable
  run output, a crashed run thread or a crashed dispatcher step become lane errors / log lines instead of silent
  stalls; a waiter on a build of the same tree gets that build's error text; close() stops the pool at shutdown;
  snapshot() also gives lab threads per owner.
- Robustness: a job's callback runs before its threads are released (a challenge's next job is pending
  before its pair can go to anything else); only docker-level failures (rc 125/126/127, "Error response from daemon")
  are lane errors (retried by the orchestrator); a container that ran but printed no record, or exceeded its time
  limit, is that side's invalid run (no retry, so a solver cannot buy a re-run by killing the runner); test runs and
  builds have `--ulimit fsize` (2 GB per file) and test runs a 2 GB tmpfs /tmp.
"""
import hashlib, json, os, subprocess, threading, time, uuid

HERE = os.path.dirname(os.path.abspath(__file__))
FSIZE = str(2 * 1024 ** 3)       # bytes: the largest file a build or a test run may write (disk bound)
TMPFS = "/tmp:rw,exec,size=2g,mode=1777"


def docker_failed(rc, err):
    """A failure of docker itself (the container did not run as asked), not of the program in it."""
    return rc in (125, 126, 127) or "Error response from daemon" in (err or "")


def tree_key(app_dir):
    h = hashlib.sha256()
    for dp, dn, fn in sorted(os.walk(app_dir)):
        dn.sort()
        for f in sorted(fn):
            p = os.path.join(dp, f)
            rel = os.path.relpath(p, app_dir)
            h.update(rel.encode() + b"\0")
            if os.path.islink(p):
                h.update(b"L" + os.readlink(p).encode())
            elif os.path.isfile(p):
                with open(p, "rb") as fh:
                    h.update(hashlib.sha256(fh.read()).digest())
    return h.hexdigest()[:16]


class Job:
    def __init__(self, kind, tag, owner, runs, cb, prio):
        self.kind, self.tag, self.owner, self.runs, self.cb, self.prio = kind, tag, owner, runs, cb, prio
        self.t = time.time(); self.cancelled = False; self.containers = []; self.cpus = []


class TestPool:
    def __init__(self, cfg, dev_image, tagp, log):
        L = cfg["testpool"]
        self.pairs = [tuple(p) for p in L["pairs"]]
        self.infra = ",".join(map(str, L["infra_cpus"]))
        self.mem = f"{int(L.get('memory_mb', 8192))}m"
        self.max_pairs_ch = int(L.get("max_pairs_per_challenge", 4))
        self.lab_reserved = int(L.get("lab_reserved_threads", 6))
        self.max_lab_agent = int(L.get("max_lab_threads_per_agent", 4))
        self.build_parallel = int(L.get("build_parallel", 2))
        self.build_timeout = int(L.get("build_timeout_s", 600))
        self.dev_image, self.tagp, self.log = dev_image, tagp, log
        self.imgp = tagp.split("-r")[0] if "-r" in tagp else tagp      # image names are shared across runs
        self.busy = {}                      # cpu -> Job
        self.pending = []                   # Jobs
        self.cv = threading.Condition()
        self.build_sem = threading.Semaphore(self.build_parallel)
        self.build_lock = threading.Lock(); self.building = {}; self.build_err = {}
        self.final_mode = False
        self.closed = False
        self.stats = {"runs": 0, "pair_runs": 0, "lab_runs": 0, "cancelled": 0}
        self.base_lock = threading.Lock(); self.base_image = None
        threading.Thread(target=self._dispatch, daemon=True, name="testpool").start()

    # ---------------- images
    def _base(self):
        """dev image + /app (except /app/instances) owned by uid 65534, committed once per dev image."""
        with self.base_lock:
            if self.base_image:
                return self.base_image
            dig = subprocess.run(["docker", "image", "inspect", "-f", "{{.Id}}", self.dev_image], capture_output=True,
                                 text=True, check=True).stdout.strip().split(":")[-1][:12]
            img = f"{self.imgp}-testbase:{dig}"
            if subprocess.run(["docker", "image", "inspect", img], capture_output=True).returncode != 0:
                name = f"{self.tagp}-testbase-{uuid.uuid4().hex[:6]}"
                try:
                    subprocess.run(["docker", "run", "--name", name, "--network", "none", "--cpuset-cpus", self.infra,
                                    "--entrypoint", "sh", self.dev_image, "-c",
                                    "find /app -path /app/instances -prune -o -exec chown 65534:65534 {} + && "
                                    "chmod 1777 /tmp"], check=True, capture_output=True, timeout=600)
                    subprocess.run(["docker", "commit", name, img], check=True, capture_output=True, timeout=600)
                finally:
                    subprocess.run(["docker", "rm", "-f", name], capture_output=True)
                self.log(f"testpool: base image {img}")
            self.base_image = img
            return img

    def image_for(self, app_dir, label):
        """Build (once) the candidate image for app_dir (the candidate's app/ overlay). Returns (image, None) or (None, why)."""
        key = tree_key(app_dir)
        img = f"{self.imgp}-cand:{key}"
        if subprocess.run(["docker", "image", "inspect", img], capture_output=True).returncode == 0:
            return img, None
        with self.build_lock:
            ev = self.building.get(key)
            if ev is None:
                ev = self.building[key] = threading.Event(); mine = True
            else:
                mine = False
        if not mine:
            ev.wait()
            ok = subprocess.run(["docker", "image", "inspect", img], capture_output=True).returncode == 0
            return (img, None) if ok else (None, self.build_err.get(key) or "build failed (see the first build of this tree)")
        try:
            with self.build_sem:
                res = self._build(app_dir, img, label)
            self.build_err[key] = res[1]
            return res
        finally:
            ev.set()
            with self.build_lock:
                self.building.pop(key, None)

    def _build(self, app_dir, img, label):
        name = f"{self.tagp}-build-{uuid.uuid4().hex[:8]}"
        tops = sorted({os.path.relpath(os.path.join(dp, x), app_dir).split(os.sep)[0]
                       for dp, dn, fn in os.walk(app_dir) for x in dn + fn}) if os.path.isdir(app_dir) else []
        bad = [t for t in tops if t in ("instances",) or t.startswith("-") or "'" in t]
        if bad:
            return None, f"refused: the candidate writes {bad}"
        chown = " ".join(f"'/app/{t}'" for t in tops)
        script = ((f"chown -R 65534:65534 {chown} && " if tops else "") +
                  "exec setpriv --reuid=65534 --regid=65534 --clear-groups env HOME=/tmp python3 -I /harness/build_run.py")
        try:
            subprocess.run(["docker", "create", "--name", name, "--network", "none", "--cpuset-cpus", self.infra,
                            "--memory", "8g", "--pids-limit", "4096", "--ulimit", f"fsize={FSIZE}:{FSIZE}",
                            "-v", f"{os.path.join(HERE, 'build_run.py')}:/harness/build_run.py:ro",
                            "--entrypoint", "sh", self._base(), "-c", script],
                           check=True, capture_output=True, timeout=120)
            if os.path.isdir(app_dir) and os.listdir(app_dir):
                subprocess.run(["docker", "cp", app_dir + "/.", f"{name}:/app/"], check=True, capture_output=True, timeout=300)
            p = subprocess.run(["docker", "start", "-a", name], capture_output=True, text=True, timeout=self.build_timeout + 120)
            last = (p.stdout or "").strip().splitlines()[-1:] or ["{}"]
            try:
                err = json.loads(last[0]).get("error")
            except Exception:
                err = f"build runner output unreadable: {(p.stdout or '')[-500:]} {(p.stderr or '')[-500:]}"
            if err:
                self.log(f"testpool: build of {label} failed: {str(err)[:300]}")
                return None, str(err)[-3000:]
            subprocess.run(["docker", "commit", name, img], check=True, capture_output=True, timeout=300)
            self.log(f"testpool: built {label} -> {img}")
            return img, None
        except Exception as e:  # noqa: BLE001 - report every build failure to the caller
            return None, f"build error: {e}"
        finally:
            subprocess.run(["docker", "rm", "-f", name], capture_output=True)

    # ---------------- jobs
    def submit_pair(self, kind, tag, owner, run_a, run_b, cb):
        """run_x = dict(image, instance, seconds, env). cb(job, rec_a, rec_b) is called from a worker thread."""
        j = Job(kind, tag, owner, [run_a, run_b], cb, 0 if kind == "final" else 1)
        with self.cv:
            self.pending.append(j); self.cv.notify_all()
        return j

    def submit_single(self, tag, owner, run, cb):
        j = Job("lab", tag, owner, [run], cb, 2)
        with self.cv:
            self.pending.append(j); self.cv.notify_all()
        return j

    def cancel(self, tag_prefix):
        """Cancel every pending or running job whose tag starts with tag_prefix; running containers are killed."""
        kill = []
        with self.cv:
            for j in list(self.pending):
                if j.tag.startswith(tag_prefix):
                    j.cancelled = True; self.pending.remove(j); self.stats["cancelled"] += 1
            for j in set(self.busy.values()):
                if j.tag.startswith(tag_prefix) and not j.cancelled:
                    j.cancelled = True; kill += j.containers; self.stats["cancelled"] += 1
        for c in kill:
            subprocess.run(["docker", "kill", c], capture_output=True)

    def close(self):
        """Shutdown: start nothing more, cancel (kill) everything pending or running."""
        with self.cv:
            self.closed = True
            self.cv.notify_all()
        self.cancel("")

    def snapshot(self):
        with self.cv:
            run, lab = {}, {}
            for cpu, j in self.busy.items():
                run.setdefault(j.kind, set()).add(j.tag)
                if j.kind == "lab":
                    lab[j.owner] = lab.get(j.owner, 0) + 1
            pend = {}
            for j in self.pending:
                pend[j.kind] = pend.get(j.kind, 0) + 1
            return {"busy_threads": len(self.busy), "threads": 2 * len(self.pairs), "pending": len(self.pending),
                    "pending_by_kind": pend, "running": {k: len(v) for k, v in run.items()},
                    "lab_threads": lab, "final_mode": self.final_mode, "closed": self.closed, **self.stats}

    # ---------------- dispatcher
    def _free_pairs(self):
        return [p for p in self.pairs if p[0] not in self.busy and p[1] not in self.busy]

    def _half_free(self):
        return [c for p in self.pairs for c, o in ((p[0], p[1]), (p[1], p[0])) if c not in self.busy and o in self.busy]

    def _pick(self):
        """Choose (job, cpus) to start, or None. Called with self.cv held."""
        lab_waiting = any(j.kind == "lab" for j in self.pending)
        running_by_tag, lab_by_owner = {}, {}
        for j in set(self.busy.values()):
            if j.kind in ("challenge", "final"):
                running_by_tag[j.tag.rsplit("#", 1)[0]] = running_by_tag.get(j.tag.rsplit("#", 1)[0], 0) + 1
            elif j.kind == "lab":
                lab_by_owner[j.owner] = lab_by_owner.get(j.owner, 0) + 1
        free_pairs = self._free_pairs()
        pair_threads_used = 2 * sum(running_by_tag.values())
        total = 2 * len(self.pairs)

        def okc(j):
            if j.kind == "final":
                return True
            if self.final_mode:
                return False
            if running_by_tag.get(j.tag.rsplit("#", 1)[0], 0) >= self.max_pairs_ch:
                return False
            if lab_waiting and pair_threads_used + 2 > total - self.lab_reserved:
                return False
            return True
        cands = [j for j in self.pending if j.kind in ("final", "challenge") and okc(j)]
        # 1-2: pair jobs (final first, then challenges round-robin by how many pairs each challenge already holds)
        if free_pairs and cands:
            cands.sort(key=lambda j: (j.prio, running_by_tag.get(j.tag.rsplit("#", 1)[0], 0), j.t))
            return cands[0], list(free_pairs[0])
        # 3: lab single jobs, fair share. None while a final job waits for a pair; none beyond the lab reservation
        # while a challenge job that may start waits for a whole pair (the lab-held pairs then drain)
        labs = [j for j in self.pending if j.kind == "lab"]
        if labs and any(j.kind == "final" for j in self.pending):
            labs = []
        if labs and cands and sum(lab_by_owner.values()) >= self.lab_reserved:
            labs = []
        if labs:
            free = self._half_free() or [c for p in self._free_pairs() for c in p]
            if free:
                owners_waiting = {j.owner for j in labs}
                def okl(j):
                    n = lab_by_owner.get(j.owner, 0)
                    return n < self.max_lab_agent or len(owners_waiting) == 1 or all(
                        lab_by_owner.get(o, 0) >= self.max_lab_agent for o in owners_waiting if o != j.owner)
                labs = [j for j in labs if okl(j)]
                if labs:
                    labs.sort(key=lambda j: (lab_by_owner.get(j.owner, 0), j.t))
                    return labs[0], [free[0]]
        return None

    def _pick_safe(self):
        if self.closed:
            return None
        try:
            return self._pick()
        except Exception as e:  # noqa: BLE001 - a bug in one decision must not stop the pool
            self.log(f"testpool: dispatcher error: {e!r}")
            return None

    def _dispatch(self):
        while True:
            with self.cv:
                pick = self._pick_safe()
                while pick is None:
                    self.cv.wait(timeout=5)
                    pick = self._pick_safe()
                j, cpus = pick
                self.pending.remove(j)
                j.cpus = cpus
                for c in cpus:
                    self.busy[c] = j
            threading.Thread(target=self._run_job, args=(j,), daemon=True).start()

    def _run_one(self, j, run, cpu, out, i):
        try:
            self._run_one_inner(j, run, cpu, out, i)
        except Exception as e:  # noqa: BLE001 - reported as a lane error, never a silent hole
            out[i] = {"instance": run.get("instance"), "A": None, "status": f"lane error: {e!r}"[:300], "cpu": cpu}

    def _run_one_inner(self, j, run, cpu, out, i):
        name = f"{self.tagp}-test-c{cpu}-{uuid.uuid4().hex[:8]}"
        j.containers.append(name)
        if j.cancelled:
            out[i] = {"instance": run["instance"], "A": None, "status": "lane cancelled", "cpu": cpu, "wall": 0.0}
            return
        env = []
        for k, v in (run.get("env") or {}).items():
            env += ["-e", f"{k}={v}"]
        argv = ["docker", "run", "--rm", "--name", name, "--user", "65534:65534", "-e", "HOME=/tmp",
                "--network", "none", "--cpuset-cpus", str(cpu), "--cpus", "1", "--tmpfs", TMPFS,
                "--ulimit", f"fsize={FSIZE}:{FSIZE}",
                "--memory", self.mem, "--memory-swap", self.mem, "--pids-limit", "1024", "--cap-drop", "ALL",
                "--security-opt", "no-new-privileges:true", *env,
                "-v", f"{os.path.join(HERE, 'test_run.py')}:/harness/test_run.py:ro", "--entrypoint", "python3",
                run["image"], "-I", "/harness/test_run.py", run["instance"], str(run["seconds"])]
        t0 = time.time()
        limit = float(run["seconds"]) + 180
        p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors="replace")
        res, killed = {}, None

        def reader():
            res["out"], res["err"] = p.communicate()
        rt = threading.Thread(target=reader, daemon=True)
        rt.start()
        while rt.is_alive():
            rt.join(timeout=2)
            if not rt.is_alive():
                break
            if j.cancelled and killed is None:      # cancelled: kill our own container (also if cancel() came early)
                killed = "lane cancelled"
                subprocess.run(["docker", "kill", name], capture_output=True)
            elif time.time() - t0 > limit and killed is None:
                killed = "lane timeout"
                subprocess.run(["docker", "kill", name], capture_output=True)
            elif time.time() - t0 > limit + 120:    # the docker client itself hangs: give up on it
                p.kill()
        rt.join()
        line = (res.get("out") or "").strip().splitlines()[-1:] or [""]
        rec = None
        if killed is None and line[0].startswith("{"):
            try:
                rec = json.loads(line[0])
            except ValueError:
                rec = None
        if not isinstance(rec, dict) or "A" not in rec:
            err = (res.get("err") or "")[-300:]
            if killed == "lane cancelled":
                status = killed
            elif killed is None and docker_failed(p.returncode, err):   # docker itself failed: retried upstream
                status = f"lane error rc={p.returncode}: {err}"
            elif killed:     # the container outlived its limit: that side's invalid run (no retry)
                status = f"no result: the test run exceeded {round(limit)} s and was killed"
            else:            # the container ran but printed no record (e.g. its runner was killed): invalid, no retry
                status = f"no result from the test run (exit {p.returncode})"
            rec = {"instance": run["instance"], "A": None, "status": status}
        rec.update(cpu=cpu, wall=round(time.time() - t0, 1))
        out[i] = rec

    def _run_job(self, j):
        out = [None] * len(j.runs)
        ths = [threading.Thread(target=self._run_one, args=(j, r, c, out, i)) for i, (r, c) in enumerate(zip(j.runs, j.cpus))]
        for t in ths:
            t.start()
        for t in ths:
            t.join()
        for i, r in enumerate(j.runs):
            if out[i] is None:
                out[i] = {"instance": r.get("instance"), "A": None, "status": "lane error: no result", "cpu": None}
        # the callback runs while the job still holds its threads: a challenge's next job is pending before the pair
        # can be handed to anything else
        if not j.cancelled:
            try:
                j.cb(j, *out)
            except Exception as e:  # noqa: BLE001 - a callback error must not kill the lane
                self.log(f"testpool: callback error for {j.tag}: {e!r}")
        with self.cv:
            for c in j.cpus:
                self.busy.pop(c, None)
            self.stats["runs"] += len(j.runs)
            self.stats["pair_runs" if len(j.runs) == 2 else "lab_runs"] += 1
            self.cv.notify_all()
