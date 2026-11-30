#!/usr/bin/env python3
"""Write the absolute path of this repository into the setup files, where they say __GE_ROOT__.

usage: python3 configure.py
Run it once after cloning (and again after moving the repository, starting from a clean checkout).
Run records under open_problem/run_r1 and open_problem/posthoc_eval are not touched.
"""
import os

ROOT = os.path.dirname(os.path.abspath(__file__))
TOKEN = "__GE_ROOT__"
SKIP = {".git", ".envs", "benchmarks", "run_r1", "posthoc_eval"}
changed = 0
for dp, dns, fns in os.walk(ROOT):
    dns[:] = [d for d in dns if d not in SKIP]
    for fn in fns:
        path = os.path.join(dp, fn)
        if path == os.path.abspath(__file__):
            continue
        try:
            with open(path, encoding="utf-8") as f:
                text = f.read()
        except (UnicodeDecodeError, OSError):
            continue
        if TOKEN in text:
            with open(path, "w", encoding="utf-8") as f:
                f.write(text.replace(TOKEN, ROOT))
            changed += 1
print(f"{changed} files now use {ROOT}")
