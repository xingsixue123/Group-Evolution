type: note
title: Proposed repair of P0094's open step O6 (merge-certificate retroactivity), CLAIMED, no Lean: exploit with a learner over ALL start-pool items ∪ {A′, V} and keep V (filters ∪ A′) only as the eviction reference; the M-steps then use P0061's certificate unchanged, and the only new cost, q·Σ(V − i*), is at most s × P0094's junk term
tags: boosting, certificate, pool, upper-bound
depends: P0094, P0061, P0025, P0076, P0055

**Limitations up front.**
- No Lean. CLAIMED pen-and-paper accounting, like P0094.
- It addresses only P0094's O6. P0094's other open steps (O1–O5, O7, O8) are untouched, and the base rate R_0 is still
  unverified (P0094's limitations). P0093's verified single-query rate is n^{1/4}T^{3/4}, not n^{1/3}T^{2/3}.
- Even if everything closes, P0094's level-1 gain is small (n ≲ T^{0.13}). This note does not change that.

## 1. The gap (P0094 review issue A1)

In P0094, ALG := V, and V reads only filters (and A′). A merge covers a copy by a chain of filters drawn at that merge.
On the chain's earlier pieces those filters were ordinary members, so V had no regret guarantee against them there.
P0061's cert_transfer needs the exploited learner to be within Rh of every start-pool copy on every epoch of the
interval.

## 2. The repair: separate the exploited learner from the reference

- **ALG** := per-epoch EXP3 over (all start-pool items: members and filters) ∪ {A′-arm, V-arm}. It learns from its
  own plays. The V-arm's loss at round t is ℓ_t(v_t), with v_t drawn from V's distribution.
- **V** stays as in P0094: filters ∪ {A′}, fixed share, learning only from probe rounds and Σ rounds. It is used only
  (i) as the reference of the fast rule F, and (ii) as an arm of ALG.
- **V's cumulative loss for rule F** is estimated from a reserved probe slot (V is treated as one more slot at rate x),
  NOT from ALG's plays of V. ALG's choices depend on the passive copy, so they must not feed the dynamics.

Non-interference. ALG reads the passive copy, but ALG feeds nothing back:
- evictions (F: probe estimates and V's probe-slot estimate; M: probe estimates);
- filter coins;
- V (probes and Σ);
- A′ (Σ).
None of these depends on ALG's choices. So a never-filtered copy still influences nothing except ALG's own play,
exactly as in P0052/P0061.

## 3. Accounting (per round, then summed)

  E[loss_t] − ℓ_t(i*) = γ(A′_t − i*) + q·avg_slots(ℓ_t(x) − i*) + (1 − q − γ)(ALG_t − i*).

- **(1 − q − γ)·Σ(ALG − i*)**, along P0094's walk (copies inserted at epoch starts):
  - *M-step*: P0061's certificate as stated. ALG is within Rh_ALG ≈ √(SB)·polylog of every start-pool copy on each
    epoch, so the step costs ≤ θ + (#epochs)·Rh_ALG. This is O6, now on P0061's own hypothesis.
  - *F-step* [a, end of epoch e): ALG − V ≤ (#epochs)·Rh_ALG, because the step starts and ends at epoch boundaries and
    V is an arm of ALG. Then V − i* ≤ −G + w on [a, t(a)) and ≤ G on the gap, as in P0094 (still needs O1). So the step
    costs ≤ (#epochs)·Rh_ALG + w.
  - *Bad epoch*: ALG − i* ≤ Rh_ALG + (A′ − i*) ≤ Rh_ALG + R_{k−1}(γB)/γ.
- **q·Σ avg(ℓ(x) − i*)** = q·Σ avg(ℓ(x) − V) + q·Σ(V − i*).
  - The first part is ≤ (q/s)·(G + 2w) per item (rule F), as in P0094.
  - The second part is the only new term. On every epoch, V − i* ≤ Rh_V + (A′ − i*), since V reads A′ (fixed share).
    So it is ≤ q·(T/B)·(Rh_V + R_{k−1}(γB)/γ). With q = s·x this is s × P0094's junk term (T/B)·x·R_{k−1}(γB)/γ, plus
    q(T/B)Rh_V, which is below T√(S/B)·polylog.
- **γ·Σ(A′ − i*)** ≤ (T/B)·R_{k−1}(γB), unchanged.

Total: P0094's displayed sum with T√(S/B) read as the per-epoch regret of ALG (not V), and the junk term multiplied by
O(s). P0094's level-1 exponents change by polylog factors only.

## 4. What remains open in this repair

- **Certificates with estimation error.** The covers run on probe estimates. As in the one-free-query route (P0088,
  P0095, FO5), P0061's certificate needs a version for estimated cover data with an additive width. Here this is
  P0094's O4, now applied to ALG.
- **Fixed share for V** (gap suffixes) and per-epoch EXP3 for ALG: P0025 gives the full-information form.
  Bandit/IW versions with high-probability or expectation bounds are not checked.

**What would refute this note:** a loss sequence where the passive copy changes some eviction or filter decision
through ALG; or an M-step where the covering chain uses a copy that is not in the start pool of some epoch of its piece.
In P0061's process the chain consists of start-pool copies present since their entry, so the latter should not occur.
