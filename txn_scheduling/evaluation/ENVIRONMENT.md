# Evaluation environment

All numbers in `../result/`, `baselines/outputs/` and `../run_r1/` were measured on one machine.

## Machine

| Item | Value |
|---|---|
| CPU | AMD Ryzen 9 9900X, 12 cores, 2 hardware threads per core (24 logical CPUs), max 5.66 GHz, L3 64 MiB (2 × 32 MiB) |
| Memory | 123.5 GiB (`MemTotal`) |
| OS | Ubuntu 22.04.5 LTS, Linux 6.8.0-138-generic |
| Docker | 29.9.2 |
| Image | `python:3.12-slim` + numpy 2.1.3 (`image/Dockerfile`); Python 3.12.16 inside; image id `sha256:3508ff377f9e…` |
| Task files | Frozen copies of CORAL `0123dfb` `examples/ADRS/txn_scheduling` (`txn_eval/frozen/`), byte-identical to the benchmark (checked at image build and again by the final judging) |

## Limits of one run

Every run of a program, ours or a baseline, is the same: an offline container (`--network none`) runs the program's `get_random_costs()` in a child process with a 600 s wall-clock limit (the task's limit) and an address-space limit of 8 GiB, on one logical CPU. In the run's checks and in the final judging, each run had a container of its own (`--cpuset-cpus` one logical CPU, `--cpus 1`, `--memory 4g`). In the baseline reruns, the 4 parallel runs of a program shared one container pinned to 4 logical CPUs on 4 physical cores (`--memory 12g`); the 4 run processes were not pinned individually, so the kernel spread them over the 4 CPUs.

**One physical core per run.** The CPU has two hardware threads per core. When the other thread of the same core was busy, the simulator's throughput on a thread dropped to 65% (10,932 vs 7,074 cost evaluations in 8 s; a busy thread on a different core: 10,776). Programs that search for a fixed time would therefore score differently depending on unrelated work. In the run's checks and in all reruns, each run was given one logical CPU of a physical core of its own, and the other hardware thread of that core was given to no container (the run's CPU layout is `harness/scripts/cpulayout.py`, setting `cpusets.whole_cores`).

| Measurement | Logical CPUs of the runs (their idle siblings) | Runs at a time |
|---|---|---|
| Checks during the run, slot 0 / slot 1 | 4–7 (16–19) / 8–11 (20–23) | 4 per check |
| Final judging of the final program | 4–7 (16–19) | 4 |
| Baseline reruns: our P0006 | 8–11 (20–23) | 4 |
| Baseline reruns: public programs | 0–3 (12–15) | 4 |

The final judging and the two baseline groups ran at the same time, after the run had stopped (no agents running). The agents' own containers, during the run, used CPUs 0–3 and 12–15 only.

## Commands

The judging command for one program (from `reproduce.sh`; `--runs` official runs, `--gen-runs` relabeled runs):

```bash
docker run --rm --network none --cpuset-cpus 0,1,2,3 --memory 16g -v "$PWD/result:/r:ro" \
  --entrypoint python3 txn-pool:0123dfb -I -B /opt/txn_eval/txn_eval.py eval /r/initial_program.py \
  --runs 3 --gen-runs 1 --jobs 4
```

`txn_eval.py` reports, for every run, the makespan of each workload, the total, the time taken and validity, then the score (the worst total over the official runs) and the generality ratio.
