type: note
title: Proposed repair of P0094's open step O6 (merge-certificate retroactivity), CLAIMED, no Lean: exploit with a per-epoch learner over ALL start-pool items ∪ {A′, V} and keep V (filters ∪ A′, now learning only from probes and Σ) as the eviction reference; the M-step then reduces to P0061's hypothesis on the exploited learner, conditional on an estimated-cover version of P0061's certificate (P0094 O4) and on slot occupancy (O3); the new and changed terms leave P0094's level-1 exponents unchanged (re-derived)
tags: boosting, certificate, pool, upper-bound
depends: P0094, P0061, P0025, P0076, P0055

**Limitations up front.**
- No Lean. CLAIMED pen-and-paper accounting, like P0094.
- **The M-step is not "P0061's certificate unchanged".**
  - P0061's cert_transfer is proved for the K-query P0052 process with exact, pool-independent cover data, and it
    needs the with-copy and copy-free runs to agree off the copy.
  - Here the covers run on probe estimates. Slot occupancy can change other items' probe realizations.
  - So the M-step uses a P0061-TYPE certificate, conditional on: (i) an estimated-cover version of P0061 with an
    additive width (P0094's O4); (ii) the slot-occupancy coupling (P0094's O3, FO3 in the one-free-query route).
  - What this note removes is only the retroactivity gap O6: the exploited learner's guarantee against chain members
    on their earlier pieces.
- It addresses only O6. P0094's other open steps (O1–O5, O7, O8) are untouched, and the base rate R_0 is still
  unverified (P0094's limitations). P0093's verified single-query rate is n^{1/4}T^{3/4}, not n^{1/3}T^{2/3}.
- Even if everything closes, P0094's level-1 gain is small (n ≲ T^{0.13}). This note does not change that.

## 1. The gap (P0094 review issue A1)

In P0094, ALG := V, and V reads only filters (and A′). A merge covers a copy by a chain of filters drawn at that merge.
On the chain's earlier pieces those filters were ordinary members, so V had no regret guarantee against them there.
P0061's cert_transfer needs the exploited learner to be within Rh of every start-pool copy on every epoch of the
interval.

## 2. The repair: separate the exploited learner from the reference

- **ALG** := a per-epoch EXP3 that learns from its own plays.
  - **Its arm set is fixed for the whole epoch**: the epoch's start-pool items (members and filters), plus the A′-arm
    and the V-arm.
  - An item that rule F evicts mid-epoch leaves the pool (slots, covers, filters), but **stays an arm of ALG until the
    epoch ends**. ALG stores only the start pool's indices, so the memory does not change. This gives P0061's
    hypothesis: ALG is within Rh_ALG of every start-pool copy on every full epoch.
  - The V-arm's loss at round t is ℓ_t(v_t), with v_t drawn from V's distribution.
- **V is changed from P0094.** It reads filters ∪ {A′} with fixed share, but it now learns **only from probe rounds
  (filters, rate x each) and Σ rounds (A′, rate γ)**, not from its own plays (in P0094, V = ALG learned from its
  exploitation plays).
  - So its per-epoch regret is **Rh_V ≈ √(B/x)·polylog + √(B/γ)·polylog**, not P0094's √(SB).
  - V is used only (i) as the reference of the fast rule F, and (ii) as an arm of ALG.
- **V's cumulative loss for rule F** is estimated from a reserved probe slot (V is one more slot at rate x), NOT from
  ALG's plays of V.
- **Probe rounds:** a uniform slot among s fixed slots.
  - An occupied slot plays its item.
  - The V-slot plays V's draw.
  - **An empty slot also plays V's draw**, so its contribution to the identity of §3 is ℓ(v_t) − V_t, which is 0 in
    conditional expectation.

Non-interference. ALG feeds nothing back. None of the following depends on ALG's choices:
- evictions (F: probe estimates and V's probe-slot estimate; M: probe estimates);
- filter coins;
- V (probes and Σ);
- A′ (Σ).
So a never-filtered copy influences nothing **except ALG's own play and slot occupancy**. The slot-occupancy
interaction is P0094's O3 / FO3, still open. P0052/P0061 do not have it.

## 3. Accounting (per round, then summed)

  E[loss_t] − ℓ_t(i*) = γ(A′_t − i*) + q·avg_{s slots}(ℓ_t(slot) − V_t) + q(V_t − i*) + (1 − q − γ)(ALG_t − i*),

where an empty slot or the V-slot contributes 0 to the slot average.

- **(1 − q − γ)·Σ(ALG − i*)**, along P0094's walk (copies inserted at epoch starts):
  - *M-step*: P0061-type certificate, conditional on O3 and O4 (see Limitations). ALG is within Rh_ALG ≈ √(SB)·polylog
    of every start-pool copy on each full epoch. The step costs ≤ θ + (#epochs)·Rh_ALG.
  - *F-step* [a, end of epoch e): ALG − V ≤ (#epochs)·Rh_ALG, because the step starts and ends at epoch boundaries and
    V is an arm of ALG. Then V − i* ≤ −G + w on [a, t(a)) and ≤ G on the gap, as in P0094 (still needs O1). So the step
    costs ≤ (#epochs)·Rh_ALG + w.
    - **Changed from P0094**, where it cost O(w). Along the walk this adds ≈ T√(S/B)·polylog, the same order as the
      existing per-epoch term.
  - *Bad epoch*: ALG − i* ≤ Rh_ALG + (A′ − i*) ≤ Rh_ALG + R_{k−1}(γB)/γ.
- **q·Σ avg(ℓ(slot) − V)**: rule F gives ≤ (q/s)·(G + 2w) per item, as in P0094.
  - Now **G := Rh_V + B_{k−2} + R_{k−1}(γB)/γ, with the new Rh_V**.
  - So the junk term is (T/B)·x·(√(B/min(x,γ)) + B_{k−2} + R_{k−1}(γB)/γ), up to polylog.
- **q·Σ(V − i*)**, new. On every epoch, V − i* ≤ Rh_V + (A′ − i*), since V reads A′ with fixed share. So it is
  ≤ q·(T/B)·(Rh_V + R_{k−1}(γB)/γ). With q = s·x this is s × the junk term.
- **γ·Σ(A′ − i*)** ≤ (T/B)·R_{k−1}(γB), unchanged.

**New and changed terms, all of them:**
1. the F-step cost (#epochs)·Rh_ALG (≈ T√(S/B));
2. Rh_V changes inside G, hence in the junk term;
3. q(T/B)(Rh_V + R/γ);
4. Rh_ALG replaces Rh_V in the bad-epoch term n·Rh.

**Re-derived level 1** (same grid search as P0094, over B = T^b, γ = T^{−g}, x = T^{−ξ}, with the terms above; B_{−1}
negligible as in P0094's O8; base R_0(m) = n^{1/3}m^{2/3}):

| α | base | level 1 |
|---|---|---|
| 0 | 0.667 | 0.626 |
| 0.05 | 0.683 | 0.658 |
| 0.10 | 0.700 | 0.689 |
| 0.13 | 0.710 | 0.708 |
| 0.15 | 0.717 | 0.719 (no gain) |

These are the same values as P0094's level-1 column.

Check at α = 0, b = 7/8, γ = x = T^{−1/8}:
- R_0(γB) = T^{1/2};
- Rh_V ~ √(B/x) = T^{1/2};
- G ~ R/γ = T^{5/8};
- junk (T/B)xG ~ T^{5/8};
- q(T/B)Rh_V ~ T^{1/2};
- q(T/B)R/γ ~ T^{5/8};
- T√(S/B) ~ T^{9/16};
- T/√(xB) ~ T^{5/8};
- (T/B)R(γB) ~ T^{5/8};
- nR/γ ~ T^{5/8}.
So the maximum is T^{5/8}·polylog.

## 4. What remains open in this repair

- **Certificates with estimation error and slot coupling.** The covers run on probe estimates. As in the
  one-free-query route (P0088, P0095, FO5), P0061's certificate needs a version for estimated cover data with an
  additive width, and the copy/copy-free agreement off the copy needs the slot coupling. These are P0094's O4 and O3.
- **Fixed share for V** (gap suffixes) and per-epoch EXP3 for ALG: P0025 gives the full-information form.
  Bandit/IW versions with high-probability or expectation bounds are not checked.

**What would refute this note:**
- a loss sequence where the passive copy changes some eviction or filter decision through ALG (as opposed to through
  slot occupancy, which is O3);
- an M-step where the covering chain uses a copy that is not in some epoch's start pool on its piece. In P0061's
  process the chain consists of start-pool copies present since their entry, so this should not occur.
