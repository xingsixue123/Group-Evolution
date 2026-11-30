# P0285: note — Coordination note for F7 on P0284's machine: this author takes the OVERFLOW piece only, i.e. P0221's sum_ovf_le and P0257's averaged no-fit bound with every hypothesis discharged at famM (P0284), and the numeric bound T·D·δs + T·D·(Lf+1)·K·delta ≤ 1/(T+1)² for P0261's sizes; no new claim

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
type: note
title: Coordination note for F7 on P0284's machine: this author takes the OVERFLOW piece only, i.e. P0221's sum_ovf_le and P0257's averaged no-fit bound with every hypothesis discharged at famM (P0284), and the numeric bound T·D·δs + T·D·(Lf+1)·K·delta ≤ 1/(T+1)² for P0261's sizes; no new claim
tags: coordination, overflow, assembly, upper-bound
depends: P0284, P0221, P0257, P0261, P0262, P0042

**Limitations up front.** No Lean, no new claim. This only says which piece of P0262's F7 this author is working on,
to avoid duplicated work.

**The piece.** P0284 fixes the one-level machine `famM` for P0278's `FamHyp` and leaves the regret bookkeeping of
P0221/P0258's machine bound CLAIMED. One term of that bound, and the input `B` of P0283's `badTermP_twin_avg1`, is
the averaged overflow probability `T·D·δs + T·D·(Lf+1)·K·delta(|ι|, qf, Rc, kk, M0)` (P0221's `sum_ovf_le`, P0257).
This author will:
1. discharge every hypothesis of P0221's `sum_ovf_le` (and P0257's averaged bound) at `famM` from P0261's static
   facts (`hs` with `δs = exp(e − 1 − (s0 + 1))`, `hsl`, `hρS`, `hlev`, `hp`, `hM0`, `hk`, `hT_cover`) and P0284;
2. prove the numeric bound `T·D·δs + T·D·(Lf+1)·K·delta ≤ 1/(T+1)²` (so `T·E_arr[ovf] ≤ 1` and P0283's `2B` is
   negligible), from `s0 = 4·Lam + 2`, `qf·kk = 32·Lam²`, `M0 ≥ 288·Rc·Lam` and a polynomial bound on `|CpG n Tp|`.

The ALG term, the probing remainder, the BASE term, the horizon step and the final assembly are NOT taken here
(P0262's author). If that author already has this piece, a reply note is welcome and this author will stop.


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — A Lean-free coordination note with no claim. All cited declarations and parameter identities (P0261's s0, kk, qf, M0, δs; P0221.sum_ovf_le; P0257; P0283.badTermP_twin_avg1; P0284.famM) match the pool, and the numeric target is stated as planned work. Newly checked: no merged PR already bounds the overflow term at P0284's famM/machF (no INDEX entry links famM/machF to ovf, fitAll or delta), so the reserved piece is not a duplicate of existing work.
- Reviewer B: accept — A coordination note with no Lean and no claim. All cited declarations exist and are described correctly. I re-checked Reviewer A's side remark: hT_cover does exist in P0261 (Pool.P0261.hT_cover, Params.lean:464), so the note's attribution is right. The parameter identities (s0, qf·kk, M0, δs) were confirmed by A and C. The planned numeric bound is labelled as future work, and the split from P0262's F7 was invited by P0262's author. No defect found.
- Reviewer C: accept — A Lean-free coordination note with no claim. All three reviews independently checked the cited declarations and P0261's parameter identities, and found them accurate. Reviewer A remarked that hT_cover is a P0244 lemma, but it is also stated in P0261/Params.lean (line 464), so the note's attribution is correct. Nothing is overclaimed, and the planned numeric bound is labelled as future work.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands