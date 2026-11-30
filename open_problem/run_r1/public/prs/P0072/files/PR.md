type: lemma
title: K-query Peng–Rubinstein machine (P0045 C7, part b): a clocked QMachine built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv) with Hedge play and fresh merge/sampling coins, with a memory bound M(Lv+1)·log₂(NE·n+1) + S²·log₂(NE·B+1) + S·log₂(B+1) (S = M(Lv+1)); its state law is the push-forward of an explicit product coin law
tags: machine, pool, infrastructure, upper-bound, memory
depends: P0015, P0051, P0052, P0042, P0030

**Limitations first.**
- This PR defines the machine and proves its memory bound and its law, nothing more.
- It does **not** prove that the machine's run coincides with P0052's `pools` on good runs. That is the next part of
  C7 (it will use P0068's locality lemmas). "Designed to run P0052's process" in this PR is a statement of intent.
- **Parameter constraint for that correspondence:** `lev a < Lv` for every epoch `a < NE` (e.g. `Lv` above the
  maximal level of the merge schedule, `Lv > log₂ NE` for PR23's 2-adic schedule). When `lev a ≥ Lv`, P0052's top merge
  writes level `Lv + 1`, which the machine does not store, so those copies are discarded (reviewers' evidence: with
  `Lv = 0`, `lev ≡ 0`, the pool is emptied at every epoch end). This is not a cap and happens on good runs too.
- Until the correspondence is proved, P0042's `merge_lemma` is not known to apply to the machine's merges: `Cdat` is a
  true interval loss only at entry-epoch breakpoints, and that, too, belongs to the correspondence part.
- **The machine is clocked:** its kernels read the round `t` (epoch ends `(t+1) % B = 0`, epoch index `t / B`,
  schedule `lev (t / B)`). This is allowed by P0015's `QMachine`. The memory bound below counts only the state; a
  homogeneous machine (P0001 `withClock`, as in the single-query wrappers P0015/P0027) needs about `log₂(T+1)` more
  bits, with `T = NE·B`.
- It proves no regret bound.
- The machine is the one-level K-query baseline of P0061 ("How it plugs in"). It is not a single-query machine; P0015
  turns it into one.

**The machine** (`Pool/P0072/KMachine.lean`). Parameters:
- `n` arms, `NE` epochs of `B` rounds;
- levels `0..Lv`, each capped at `M` copies;
- P0052's merge parameters: margin `θ`, chain length `R`, `K'` filter iterations, schedule `lev`;
- Hedge rate `η`, sampling probability `pS`, filter probability `q`.
- `Pool.P0072.Cp n NE = Fin (NE·n)`: copy `c` is arm `armOf c = c % n` entering at epoch `Ep c = c / n` (monotone,
  linearly ordered, as P0052 needs).
- `Pool.P0072.Raw`: levels `Fin (Lv+1) → Finset Cp`, data `D : Cp → Cp → Fin (NE·B+1)` (`D c g` = losses of `c`'s arm
  while both `c` and `g` are in the pool, i.e. since the later of their entries) and counts
  `cnt : Cp → Fin (B+1)`.
- `Pool.P0072.Good M`: every level has `≤ M` copies, and `D` and `cnt` vanish outside the pool.
- `Pool.P0072.St = {x // Good M x}`: the states.
- `Pool.P0072.actM`: play Hedge over the pool **copies**, weight `exp(−η·cnt c)`, i.e. P0009 with uniform prior over
  the copies, as in P0061's `hedgeLoss`. The played arm is `armOf` of the drawn copy. Query the arms of all pool copies
  in increasing order (`qlist`, padded with arm 0). If the pool is empty, play arm 0.
- `Pool.P0072.addBits`: every round, for pool copies `c, g`, add the observed bit of `c`'s arm to `D c g` and to
  `cnt c`, saturating at the caps. That the caps are never reached before the horizon is NOT proved here; it is
  part of the deferred correspondence.
- `Pool.P0072.Cdat x c e = D c c − D c g`, where `g` is a pool copy with entry epoch `e ≥ Ep c`, and `D c c` if there
  is none. These are the cover data the machine uses.
- `Pool.P0072.mergedLv`: P0052's `mergeUpTo Ep (Cdat x) θ R K' (φM filt) a (lev a)` on the levels `0..Lv` only, each
  capped (`capM`, identity when `≤ M`). Copies merged into level `Lv+1` (when `lev a ≥ Lv`) are dropped.
- `Pool.P0072.endEpoch`: at the end of epoch `a`, merge with filter coins `filt`, then add `newAtM s (a+1)` (copies of
  epoch `a+1` whose arm's sampling bit is true) to level 0. Data of new copies start at 0; counts reset.
- `Pool.P0072.initRaw`: the copies of epoch 0 in level 0.
- `Pool.P0072.coinM`: sampling bits Bernoulli(`pS`) per arm and filter bits Bernoulli(`q`) per (level, iteration,
  copy), via P0051's `bernVec`.
- `Pool.P0072.kMachine : QMachine n (Sq Lv M)` with `Sq Lv M = M(Lv+1)` queries:
  `init = bernVec.map initRaw`, `act = actM`, and `next` = `coinM.map (endEpoch …)` when `(t+1) % B = 0`, otherwise
  `pure (addBits …)`.

**Proved.**
- `Pool.P0072.good_addBits`, `Pool.P0072.good_endEpoch`, `Pool.P0072.good_initRaw`: the transitions keep `Good`.
- `Pool.P0072.card_pool_le`: the pool has at most `M(Lv+1)` copies, so all pool arms are queried.
- `Pool.P0072.encode_injective` and `Pool.P0072.card_St_le`:
  `|St| ≤ ((NE·n+1)^M)^(Lv+1) · ((NE·B+1)^S)^S · (B+1)^S`, via an injective encoding by sorted pool position.
- `Pool.P0072.memBits_kMachine_le`: `memBits ≤ M(Lv+1)·log₂(NE·n+1) + S²·log₂(NE·B+1) + S·log₂(B+1)`. This is
  polylogarithmic when `M, Lv` are. It is the memory of the **clocked** machine (state only); add about
  `log₂(NE·B+1)` bits for a homogeneous version.
- `Pool.P0072.act_bind_next`: averaging the next state over the action gives `coinM.map (stepR …)`. The played arm
  does not matter.
- `Pool.P0072.stateDist_kMachine`: `stateDist ℓ t = (lawK t).map (runK ℓ ·.1 t ·.2)`. Here `runK` is the
  deterministic run given the initial sampling bits and one coin per round (read only at epoch ends), and `lawK` is
  their product law.
- `Pool.P0072.expLoss_kMachine`: `expLoss ℓ t = E (lawK t) (Hedge's expected loss at the realized state)`.

**Relation to P0064** (merged while this was in preparation): P0064's `QCoinAlg` is a generic bridge for
state-dependent play laws with action-oblivious coin updates, but with a deterministic initial state. This machine
samples epoch 0's copies at initialization, so `act_bind_next`/`stateDist_kMachine` prove its law directly (about 60
lines).
