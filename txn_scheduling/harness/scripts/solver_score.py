"""Score of a transaction-scheduling candidate (the solver track's score module, no model involved).

Fixed before any run: the trusted evaluator (/opt/txn_eval/txn_eval.py) runs the candidate on
the three official workloads and on fresh random relabelings of them (one core, 600 s per run) and costs the schedules
it returns with the frozen simulator; a candidate with an invalid, crashed or late run, or whose relabeled runs are
worse than 1.10 times its score, has no score. The score is the worst (highest) total makespan over the runs on the
official labels. Lower is better; `key()` gives a tuple that sorts candidates best-first.
"""


def key(sc):
    """Sort key, best first when used with reverse=False: (total makespan,)."""
    v = (sc or {}).get("value")
    return (float(v) if v is not None else float("inf"),)


def render(sc):
    seeds = sc.get("seeds") or []
    n = sc.get("score_n") or sum(1 for s in seeds if s is None) or len(seeds)
    ts, g = sc.get("task_score"), sc.get("generality_ratio")
    return (f"score: total makespan {sc.get('value')} (the worst over {n} runs on the official workloads; mean "
            f"{sc.get('mean')}, best {sc.get('best')}; lower is better)"
            + (f"; the task's own score of that makespan, 1e6/(1+makespan): {ts}" if ts is not None else "")
            + (f"; generality: relabeled worst = {g:.3f} x the score (limit 1.10)" if g is not None else ""))
