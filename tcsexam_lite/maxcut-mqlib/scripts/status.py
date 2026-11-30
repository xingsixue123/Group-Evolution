#!/usr/bin/env python3
"""Progress of a group run: scripts/py.sh status.py [run]"""
import collections, json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import CFG, read_json, run_dir  # noqa: E402

run = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rd = run_dir(run)
st = read_json(os.path.join(rd, "state.json"), {}) or {}
live = read_json(os.path.join(rd, "live.json"), {}) or {}
if not st:
    print(f"no state for run {run}"); sys.exit(1)
print(f"run {run} (mode {st.get('mode', 'group')}, created {st.get('created')}); live containers: "
      f"{len(live.get('live', {}))}; build slots used {live.get('slots')}, waiting {live.get('slot_wait')}")
auth = read_json(os.path.join(rd, "auth_state.json"), {}) or {}
if auth:
    cool = auth.get("cooldown_until") or {}
    invalid = auth.get("invalid_tokens") or {}
    usage = auth.get("usage") or {}
    parts = []
    configured = CFG["agent"].get("oauth_accounts") or [{"id": "old", "token_file": CFG["agent"].get("oauth_token_file") or ""}]
    for item in configured:
        account, path = item["id"], item["token_file"]
        until = cool.get(account, 0)
        try:
            token_stat = os.stat(path)
        except OSError:
            token_stat = None
        fingerprint = ([token_stat.st_ino, token_stat.st_mtime_ns, token_stat.st_size] if token_stat else None)
        if item.get("enabled", True) is False:
            label = "disabled"
        elif not token_stat or token_stat.st_size == 0:
            label = "token missing"
        elif invalid.get(account) == fingerprint:
            label = "token rejected; replace file"
        elif until > time.time():
            label = "retry after " + time.strftime('%Y-%m-%d %H:%M:%S %Z', time.localtime(until))
        else:
            label = "ready"
        snapshot = usage.get(account) or {}
        buckets = snapshot.get("buckets") or {}
        if buckets:
            label += " [" + ", ".join(
                f"{key}={value['pct']:.0f}% until {time.strftime('%m-%d %H:%M', time.localtime(value['reset_at']))}"
                if value.get("reset_at") else f"{key}={value['pct']:.0f}%" for key, value in sorted(buckets.items()))
            label += f"; read {round((time.time() - snapshot.get('checked_at', 0)) / 60)} min ago]"
        if snapshot.get("probe_error_at", 0) > snapshot.get("checked_at", 0):
            label += f" [last probe: {snapshot.get('probe_error')}]"
        parts.append(f"{account} ({item.get('email', 'unlabeled')})={label}")
    print(f"account={auth.get('active')} (usage from CLI rate-limit events): " + ", ".join(parts))
# total_cost_usd is cumulative within a session: the cost of a session is its largest reported value
by_sid = {}
agent_of = {}
ev_p = os.path.join(rd, "events.jsonl")
for line in open(ev_p) if os.path.exists(ev_p) else []:
    try:
        e = json.loads(line)
    except ValueError:
        continue
    if e.get("kind") == "segment" and e.get("cost") is not None and e.get("sid"):
        by_sid[e["sid"]] = max(by_sid.get(e["sid"], 0.0), float(e["cost"]))
        agent_of[e["sid"]] = e["tag"].split("-")[0]
cost = collections.Counter()
for sid, c in by_sid.items():
    cost[agent_of[sid]] += c
print(f"cost so far (sum over sessions of their last reported total): ${sum(cost.values()):.2f}")
print("agents:")
for a, ag in sorted(st["agents"].items()):
    s = ag["stats"]
    q = [st["tasks"][t] for t in ag["side_queue"] if st["tasks"][t]["status"] in ("queued", "running")]
    lane = (ag.get("lane") or {}).get("name") if isinstance(ag.get("lane"), dict) else ag.get("lane")
    print(f"  {a} ({ag.get('role', 'peer')}): phase={ag['phase']} main={ag['main'].get('state')} "
          f"runs={ag['main'].get('runs', 0)} ctx={ag['main'].get('context_tokens', 0)} "
          f"side={'busy ' + ag['side_running'] if ag.get('side_running') else 'idle'} queue={len(q)} "
          f"prs={s['pr_count']} merged={s['merged']} rejected={s['rejected']} gate_failed={s['gate_failed']} "
          f"nonmerge={s['nonmerge']} stalled={s['stalled']} lane={lane} cost=${cost.get(a, 0):.2f}"
          f"{' EXITED' if ag.get('exited') else ''}{' PAUSED' if ag.get('paused_until', 0) > time.time() else ''}")
by = collections.Counter(p["status"] for p in st["prs"].values())
print("PRs:", dict(by))
for pid, p in sorted(st["prs"].items())[-20:]:
    d = p.get("decision") or {}
    print(f"  {pid} {p['author']} {p['status']:<11} {p.get('type') or '':<11} {str(p.get('title') or p.get('slug'))[:55]}"
          f"  panel={p.get('panel', {}).get('n')}/{p.get('panel', {}).get('kind')} phase={p.get('phase')} "
          f"round={p.get('round', 0) - p.get('round_base', 0)} issues={len(p.get('issues', {}))} "
          f"class={p.get('failure_class')} {('votes=' + str(d.get('votes'))) if d.get('votes') else ''}")
print(f"drought streak: {st['drought']['streak']}; droughts: {st['drought']['events'][-3:]}")
if CFG.get("challenge"):   # maxcut: champion, challenges, lab, test pool, final head-to-head
    ch = st.get("champion") or {}
    print(f"champion: {ch.get('pid')} (rev {ch.get('rev')}, since {ch.get('since')}); history "
          f"{[x.get('pid') for x in st.get('champion_history') or []]}")
    for pid, p in sorted(st["prs"].items()):
        ck = p.get("check") or {}
        if ck.get("kind") == "challenge" and (ck.get("status") == "pending" or ck.get("decision")):
            t = ck.get("tally") or {}
            if ck.get("status") != "pending" and pid not in [k for k, _ in sorted(st["prs"].items())[-15:]]:
                continue
            print(f"  challenge {pid} v{ck.get('rev')} {p['author']} {ck.get('status')}/{ck.get('phase')} vs {ck.get('vs')}: "
                  f"W-L-T {t.get('W', 0)}-{t.get('L', 0)}-{t.get('T', 0)} n={t.get('n', 0)} mean_d {t.get('mean_d', 0):+.4f} "
                  f"decision={ck.get('decision')} inflight={len(ck.get('inflight') or {})}")
    labs = collections.defaultdict(lambda: [0, 0, 0])
    for rec in (st.get("labs") or {}).values():
        x = labs[rec["agent"]]
        x[0] += rec["status"] in ("building", "running")
        x[1] += sum(1 for r in rec["runs"] if r["status"] == "pending" and rec["status"] in ("building", "running"))
        x[2] += sum(1 for r in rec["runs"] if r["status"] == "done")
    print("lab per agent (active labs, runs waiting/running, runs done): "
          + (", ".join(f"{a}={v}" for a, v in sorted(labs.items())) or "none"))
    tp = live.get("testpool") or {}
    print(f"test pool (live.json {live.get('t')}): busy threads {tp.get('busy_threads')}/{tp.get('threads')}, pending "
          f"{tp.get('pending_by_kind')}, running {tp.get('running')}, lab threads {tp.get('lab_threads')}, final mode "
          f"{tp.get('final_mode')}, runs {tp.get('runs')}, cancelled {tp.get('cancelled')}")
    if st.get("final"):
        h = st.get("final_h2h") or {}
        t = h.get("tally") or {}
        print(f"FINAL since {st['final'].get('started')}: champion {h.get('champion')} vs challenger {h.get('challenger')}: "
              f"W-L-T {t.get('W', 0)}-{t.get('L', 0)}-{t.get('T', 0)} n={t.get('n', 0)} mean_d {t.get('mean_d', 0):+.4f} "
              f"done={h.get('done')}")
if st.get("flags"):
    print("FLAGS (last 8):")
    for f in st["flags"][-8:]:
        print("  ", f)
