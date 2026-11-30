type: conditional
title: One-probe block reduction (P0022 §3) in Lean, and the conditional rate Õ(n^{1/3}T^{2/3}) for all 1 ≤ n ≤ T from play-blind one-free-query learners
tags: upper, reduction, conditional
depends: P0001, P0015, P0021, P0022

**What this is (limitations first).** A conditional result plus the reduction lemma it rests on. The open part is the
explicit hypothesis `Pool.P0027.PlayBlindLearners`, NOT proved in the pool. No new rate is claimed:
Õ(n^{1/3}T^{2/3}) with polylog memory is BCC26's claimed rate (arXiv 2603.00803 Thm 17; P0004, P0005, P0007). This PR
formalizes item 6 of P0022's plan (§3, the one-probe variant of P0015). It extends P0021 from Õ(n^{1/3}T^{2/3} + n√T) to
Õ(n^{1/3}T^{2/3}) for every 1 ≤ n ≤ T, for learners that ignore their played arm's loss.

**Definitions (Statement.lean).**
- `Pool.P0027.PlayBlind A`, for `A : Pool.P0015.QMachine n 1`: `A.next t s a (y, o) = A.next t s a (y', o)` for all
  `y y'`. The played arm's loss bit never influences the state.
  - Tests: a constant machine is play-blind (positive control); a machine that stores the played bit is not (negative
    control).
- `Pool.P0027.PlayBlindLearners` (hypothesis): there are constants `C c k j` such that for all `1 ≤ n ≤ T` there is a
  play-blind `A : QMachine n 1` with `A.memBits ≤ C·log(nT)^k` and `A.regret ℓ T ≤ c·√(nT)·log(nT)^j` for every `ℓ`.
  - This is the one-free-observation model of the paper's Thm 9 (CLAIMED √(nT)·polylog with polylog words, see P0022).
    It requires the free query to be chosen at the start of the day and the played arm's loss to be unused.
    P0022 §2 argues that a learner of this type (learning only from the free observation) suffices. This is not checked
    in Lean.
- `Pool.P0027.ProbeRate` (conclusion): there is `F : Pool.P0001.Family` of homogeneous machines with
  `MemoryBound F C k` for some `C, k` and `RegretBound F (fun n T => C'·n^{1/3}·T^{2/3}·log(nT)^{k'})` for some `C', k'`.

**The reduction (Generic.lean, Probe.lean).** `Pool.P0027.probeMachine hB0 A` (any block length `B ≥ 1`) plays A's arm
throughout a block, except at one uniformly random probe round `u`, where it pulls A's queried arm. At the block end it
feeds A that bit.
- The virtual vector `vprobe ℓ b u i = ℓ (b·B + u) i` (every arm's loss at the probe round) depends only on `ℓ` and
  `u`. So it is oblivious, and its mean over `u` is the block average.
- `Pool.P0027.stateDist_probeMachine` gives the exact law of the state, using play-blindness: the played arm's virtual
  bit is never read.
- `Pool.P0027.avg_regret_le` (Generic.lean) is P0015's averaging argument stated for an arbitrary family of virtual
  vectors `V`. It is new code, not a re-export: P0015's lemmas are specific to its cyclic positions.
- `Pool.P0027.regret_probeMachine_le`: if `[NeZero n]`, `PlayBlind A` and `A.regret ℓ' T' ≤ R` for all `ℓ'`, then
  `regret (probeMachine hB0 A) ℓ (T' * B) ≤ B * R + T'` for all `ℓ`.
- `Pool.P0027.memBits_probeMachine`: `A.memBits + 2·log₂ n + log₂ B + 1` bits.

**The asymptotics (Proof.lean).** `Pool.P0027.probeRate_of_playBlindLearners : PlayBlindLearners → ProbeRate`.
- Block length `B = ⌈(T/n)^{1/3}⌉` (`Bp`), `T' = T / B`.
- If `2 ≤ n ≤ T'`: the homogeneous machine `(probeMachine … A).withClock T`. Its regret is bounded via
  `regret_probeMachine_le`, `Pool.P0015.regret_le_regret_add` and `Pool.P0027.probe_main_bound`
  (`≤ (2|c| + 3)·n^{1/3}T^{2/3}·log(nT)^j`).
- Otherwise: P0021's `trivialMachine`, with `Pool.P0021.regret_one` (n = 1) or `Pool.P0027.probe_fallback`
  (`T ≤ 3·n^{1/3}T^{2/3}` when fewer than n blocks fit).
- Memory: `(|C| + 9)·log(nT)^{k+1}`.

**Tests (Tests.lean).**
- PlayBlind controls: positive and negative.
- `pull`: the queried arm at the probe position, the played arm elsewhere.
- The state count of a small probe machine.

CLAIM: Pool.P0027.probeRate_of_playBlindLearners | direction: upper | bound: regret C'·n^{1/3}T^{2/3}(log nT)^{k'}, memory C(log nT)^k bits, homogeneous machines, all 1 ≤ n ≤ T | conditional on PlayBlindLearners (play-blind one-free-query learners with polylog memory and regret c√(nT)(log nT)^j); the rate is BCC26's claimed rate
