#!/usr/bin/env python3
"""Freeze / verify the benchmark checkouts in benchmarks/.

The benchmark directories are frozen (see ../CLAUDE.md). This tool never writes inside them,
except that `lock` removes write permission from their files.

python3 -I tools/benchmark_freeze.py lock [NAME ...]   # record manifest + commit, make read-only
python3 -I tools/benchmark_freeze.py verify            # exit 1 if any benchmark file changed
"""
import hashlib, json, os, stat, subprocess, sys
from datetime import datetime

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BENCH = os.path.join(ROOT, "benchmarks")
LOCK = os.path.join(ROOT, "tools", "benchmarks.lock.json")


def git(repo, *args):
    # --no-optional-locks: never refresh .git/index, so verification itself writes nothing.
    r = subprocess.run(["git", "--no-optional-locks", "-C", repo, *args], capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else None


def manifest(repo):
    files = {}
    for dirpath, dirnames, filenames in os.walk(repo):
        dirnames[:] = sorted(d for d in dirnames if d != ".git")
        for f in sorted(filenames):
            p = os.path.join(dirpath, f)
            if os.path.islink(p):
                files[os.path.relpath(p, repo)] = "symlink:" + os.readlink(p)
                continue
            h = hashlib.sha256()
            with open(p, "rb") as fh:
                for chunk in iter(lambda: fh.read(1 << 20), b""):
                    h.update(chunk)
            files[os.path.relpath(p, repo)] = h.hexdigest()
    tree = hashlib.sha256("\n".join(f"{k} {v}" for k, v in sorted(files.items())).encode()).hexdigest()
    return files, tree


def make_readonly(repo):
    for dirpath, dirnames, filenames in os.walk(repo, topdown=False):
        for name in filenames + dirnames:
            p = os.path.join(dirpath, name)
            if not os.path.islink(p):
                os.chmod(p, os.stat(p).st_mode & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH))
    os.chmod(repo, os.stat(repo).st_mode & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH))


def load():
    return json.load(open(LOCK)) if os.path.exists(LOCK) else {}


def cmd_lock(names):
    lock = load()
    names = names or sorted(d for d in os.listdir(BENCH) if os.path.isdir(os.path.join(BENCH, d)))
    for n in names:
        repo = os.path.join(BENCH, n)
        if n in lock:
            print(f"{n}: already locked at {lock[n]['locked_at']}; refusing to re-lock (needs explicit user approval)")
            continue
        if git(repo, "status", "--porcelain"):
            sys.exit(f"{n}: working tree is not clean; refusing to lock")
        files, tree = manifest(repo)
        lock[n] = {"path": os.path.relpath(repo, ROOT), "origin": git(repo, "remote", "get-url", "origin"),
                   "commit": git(repo, "rev-parse", "HEAD"), "n_files": len(files), "tree_sha256": tree,
                   "locked_at": datetime.now().isoformat(timespec="seconds"), "files": files}
        make_readonly(repo)
        print(f"{n}: locked {len(files)} files, commit {lock[n]['commit'][:10]}, tree {tree[:12]}, now read-only")
    with open(LOCK, "w") as o:
        json.dump(lock, o, indent=1, sort_keys=True)


def cmd_verify():
    lock, bad = load(), 0
    present = sorted(d for d in os.listdir(BENCH) if os.path.isdir(os.path.join(BENCH, d)))
    for n in present:
        if n not in lock:
            print(f"UNLOCKED  {n}: present in benchmarks/ but not in the lock file")
            bad += 1
    for n, e in sorted(lock.items()):
        repo = os.path.join(ROOT, e["path"])
        if not os.path.isdir(repo):
            print(f"MISSING   {n}")
            bad += 1
            continue
        files, tree = manifest(repo)
        head = git(repo, "rev-parse", "HEAD")
        if tree == e["tree_sha256"] and head == e["commit"]:
            print(f"OK        {n}: {len(files)} files, commit {head[:10]}")
            continue
        bad += 1
        changed = [k for k in files if k in e["files"] and files[k] != e["files"][k]]
        added = [k for k in files if k not in e["files"]]
        removed = [k for k in e["files"] if k not in files]
        print(f"MODIFIED  {n}: commit {str(head)[:10]} (locked {e['commit'][:10]}); "
              f"changed {len(changed)}, added {len(added)}, removed {len(removed)}")
        for k in (changed + added + removed)[:20]:
            print(f"    {k}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[1] not in ("lock", "verify"):
        sys.exit(__doc__)
    cmd_lock(sys.argv[2:]) if sys.argv[1] == "lock" else cmd_verify()
