#!/usr/bin/env python3
"""Put a public ADRS-Leaderboard solution into the EVOLVE block of the task's starting program, as run in our
same-condition reruns. The changes are mechanical: EVOLVE markers inside the solution are dropped, its
`if __name__ == "__main__":` block is disabled, and a shim gives `get_best_schedule` the signature the starting
program calls (`get_best_schedule(workload, num_seqs)`); everything outside the EVOLVE block is the starting program.

usage: python3 -I wrap.py SEED_PROGRAM SOLUTION_PY OUT_PY
"""
import re
import sys

SHIM = ('\n_gbs_orig = get_best_schedule\n'
        'def get_best_schedule(workload, num_seqs=10):\n'
        '    import inspect as _insp\n'
        '    if len(_insp.signature(_gbs_orig).parameters) >= 2:\n'
        '        return _gbs_orig(workload, num_seqs)\n'
        '    return _gbs_orig(workload)\n')


def wrap(seed: str, sol: str) -> str:
    start, end = "# EVOLVE-BLOCK-START\n", "# EVOLVE-BLOCK-END"
    pre, rest = seed.split(start, 1)
    _, post = rest.split(end, 1)
    body = "".join(l for l in sol.splitlines(keepends=True)
                   if not re.fullmatch(r"\s*# EVOLVE-BLOCK-(START|END)\s*", l))
    body = body.replace('if __name__ == "__main__":', "if False:")
    if not body.endswith("\n"):
        body += "\n"
    return pre + start + body + SHIM + end + post


if __name__ == "__main__":
    seed, sol, out = sys.argv[1:4]
    with open(out, "w", encoding="utf-8") as f:
        f.write(wrap(open(seed, encoding="utf-8").read(), open(sol, encoding="utf-8").read()))
