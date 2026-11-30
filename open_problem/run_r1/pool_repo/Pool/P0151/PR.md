type: note
title: Design Z needs no base learner (CLAIMED, exponent bookkeeping only, inherits P0136's open steps S1, S2, S4, S5): BASE enters P0136's bound only through the term (q+q_B)·R_B, so a zero-bit BASE (P0001's constant machine, R_B(m) ≤ m by Pool.P0001.regret_le) already gives Õ(n^{1/3}T^{2/3}) for every n ≤ T/polylog, and one nesting (BASE = that instance, subsampled via P0067's fixed-horizon lemma) gives Õ(n^{2/5}T^{3/5}) for every n ≤ T/polylog, not only n ≤ T^{2/7} (above T/polylog both bounds are trivial up to polylog factors); so the formal Design Z theorem should take BASE as a parameter, and P0121 is not needed on its path
tags: upper-bound, base, reference, bookkeeping
depends: P0136, P0131, P0055, P0067, P0140, P0144, P0001, P0121

**Limitations up front.**
- No Lean. Everything here is **CLAIMED**: exponent bookkeeping with polylog factors dropped, of the same type as P0136 §5
  and P0131 §2. **No regret bound is established.**
- Every statement is conditional on P0136's design and on all its open steps (S1 walk with (b″)-ends, S2 pool sizes and
  bad points with (b″), S4 concentration, S5 machine and finite precision). This note changes none of them. It changes
  only the choice of BASE and the parameters.
- The only new mathematical content is §1: P0136's bound does not use any property of BASE besides its regret, its
  independence from the pool, and its polylog memory. Everything else is arithmetic on P0136/P0131's terms.
- P0136's exponent table is taken as given. If one of its terms is wrong, the conclusions here change accordingly.
- **Feasibility side condition.** The parameters need q + q_B = (s + 1)·x ≤ 1. At level 1 (x = (n/T)^{1/3}) this is
  n ≤ T/(s + 1)^3, and at level 2 (x = T^{−(1−α)/5}) it is n ≤ T/(s + 1)^5, both a polylog factor below T. For larger n
  every claimed bound is ≥ T/polylog, i.e. trivial up to polylog factors: use the trivial bound regret ≤ T there.
  "For every n ≤ T" below means: for n ≤ T/polylog, and trivially above.

## 0. Why this matters

P0136 reaches its target T^{(3+2α)/5} (n = T^α) only for α ≤ 2/7 with the kernel-checked base P0121
(Õ(n^{1/3}T^{2/3} + n√T)). For larger α it asks for an Õ(n^{1/3}T^{2/3}) base for all n, which the pool has only
conditionally (P0027). Five PRs (P0140, P0142, P0143, P0144, P0145) then worked on step S3 (BASE as an anytime
machine built from P0121).

The point of this note: **no good base is needed.**
- A zero-bit BASE already makes Design Z an Õ(n^{1/3}T^{2/3}) learner for every n ≤ T.
- One nesting then gives the target rate for every n ≤ T.

So the critical path of the formalization changes. The Design Z theorem should be proved once, for an abstract BASE, and
applied twice. P0121's machinery is not needed for it.

## 1. Where BASE enters P0136's bound

In P0136, BASE is read only by (b″), by the empty slots, and by ALG through the BASE-expert meta-arm. Its policy b_u
is a function of its own coins and of the feedback of its own rounds. The only BASE-dependent term of P0136 §2's
identity is the BASE term

  (q + q_B)·Σ_u (⟨b_u, ℓ_u⟩ − ℓ_u(i*)),

bounded in P0136 by (1 + q/q_B)·R_B(q_B·T) via P0055.
- The certificates (§3) use only BASE's independence of the pool, and ALG's interval regret against the BASE-expert.
  Both hold for any BASE.
- The capacity argument (§4) does not involve BASE.
- The widths w_B of B̂ (Freedman at rate q_B) do not depend on BASE's quality.

For every machine, regret over m rounds is ≤ m (`Pool.P0001.regret_le`). So a trivial BASE has policy regret ≤ T over
the whole horizon, without subsampling, and the BASE term is ≤ (q + q_B)·T = (s + 1)·x·T with q_B := x.
- Trivial BASE: P0001's constant family `Pool.P0001.constFamily` (`fun _ _ hn => constMachine ⟨0, hn⟩`, built from
  `Pool.P0001.constMachine`: a fixed arm, one state, `memBits = 0`; both are defined in the module `Pool.P0001.Tests`,
  which also checks `MemoryBound constFamily 0 0` and `RegretBound constFamily (fun _ T => T)`), or a uniformly random
  arm.
- With a constant-arm BASE, the BASE-expert is simply arm 0 offered to ALG at all times, and (b″) evicts members that
  fall Λ behind arm 0.

## 2. Level 1: zero-bit BASE gives Õ(n^{1/3}T^{2/3}) for all n ≤ T

Notation of P0136 §5: n = T^α, x = T^{−a}, B_min = T^{b}, η = γ = T^{−e}, s polylog, q = s·x, q_B = x. Take

  a = b = e = (1 − α)/3.

| term (P0136 §5 / P0131 §2) | exponent at these parameters |
|---|---|
| √(nT/x) (covered-record margins) | (1 + α + a)/2 = (2 + α)/3 |
| n/η | α + e = (1 + 2α)/3 |
| T√(x/B_min) (probing; also the bank's first part and x·w_B) | 1 − (a + b)/2 = (2 + α)/3 |
| n·B_min (bad finest rounds) | α + b = (1 + 2α)/3 |
| η·s·T (ALG's variance term) | 1 − e = (2 + α)/3 |
| (T/B_min)·x·ρ and the bank's 1/η part | 1 − a − b + e = (2 + α)/3 |
| BASE term (s + 1)·x·T | 1 − a = (2 + α)/3 |

Every term is ≤ (2 + α)/3. So level 1 has the bookkeeping Õ(n^{1/3}T^{2/3}) for every n ≤ T, with no n√T term.
- The IX constraints of P0136 §5 hold with γ = T^{−e}: the bias γ(s+1)T is at exponent 1 − e, and ℓog/γ enters only
  the terms of the last two rows.
- (2 + α)/3 < 1 for α < 1. At α = 1 the bound is the trivial one.
- This is not a new rate (BCC26 claims it; P0007 and P0005 record the gap in that proof for n > T^{1/4}). It is an
  independent route to it, conditional on P0136's open steps, and it is the base of level 2.

## 3. Level 2: BASE = the level-1 instance gives Õ(n^{2/5}T^{3/5}) for all n ≤ T

Take P0131's parameters, a = (1 − α)/5, b = 3(1 − α)/5 and e = (2 − 2α)/5, as in P0136 §5. Take as BASE the level-1
family of §2, tuned for horizon H ≈ 2(q_B T + log T) and subsampled at rate q_B = x (P0055's Sub).
- The prefix bound for m ≤ H comes from P0140's `regret_prefix_le`. P0055's `regret_Sub_le` needs a bound for every
  prefix m ≤ T, and the binomial update count can exceed H. So the step is P0067's fixed-horizon subsampling lemma
  `Pool.P0067.regret_Sub_le_fixed` (regret ≤ (1/γ)(ρ + T(1+γ)^T/2^{H+1})) with its tail bound `Pool.P0067.tail_le_exp`
  (T·e^{−x} when 2(γT + x) ≤ H + 1), as in P0140. Alternatively, level 1 can be tuned for horizon T or wrapped by an
  anytime doubling wrapper. The tail term is O(1) for x = log T, so the exponents are unchanged.
- All of P0136's table except its BASE rows is at most (3 + 2α)/5, as P0136 §5 checks. Those rows do not depend on BASE.
- BASE term: (1 + q/q_B)·R_1(q_B T) with R_1(m) = Õ(n^{1/3}m^{2/3}) from §2. Its exponent is
  α/3 + (2/3)(1 − a) = α/3 + (2/3)·(4 + α)/5 = (8 + 7α)/15 ≤ (9 + 6α)/15 = (3 + 2α)/5 for all α ≤ 1.
- Side condition: level 1 needs n ≤ H, i.e. α ≤ (4 + α)/5, i.e. α ≤ 1 (up to the polylog side condition above).
- P0136's second BASE row (n√(q_B T) from P0121) does not arise, since level 1 has no n√T term.

So the level-2 bookkeeping is Õ(n^{2/5}T^{3/5}) for **every** n ≤ T. It beats Õ(n^{1/3}T^{2/3}) by T^{(1−α)/15} for every
α < 1, which matches what P0136 §5 said would follow from an all-n n^{1/3}T^{2/3} base. Memory: two nested Design Z
instances, so the bits add.

Self-check (numerical, not evidence): I minimised max over P0136's terms over (a, b, e) on a grid. With P0121 as base
the target is reached only for α ≤ 2/7 (≈ 0.7144 at α = 2/7), and nesting P0121-based instances reaches it only after
three levels for α up to 0.9. With the zero-bit base, level 1 is exactly (2 + α)/3 and level 2 is exactly (3 + 2α)/5.

**Further nesting gives nothing.** At level k ≥ 3 the rows that bind (√(nT/x), T√(x/B_min), n·B_min) do not involve
BASE. They pin a, b and e, and they already give (3 + 2α)/5. To go below T^{3/5} one has to change those terms, i.e. the
design, not the base.

## 4. Consequence for the formalization (proposal)

- **State the Design Z theorem for an abstract BASE.** The hypothesis would be a homogeneous P0001 family with memory
  ≤ C·log^k and regret ≤ R_B(m) on every prefix m ≤ H. The prefix form follows from any fixed-horizon all-sequence
  bound by P0140's `regret_prefix_le`. The conclusion would be a homogeneous family whose regret is P0136's expression
  with R_B left symbolic, and whose memory is BASE's memory plus the pool's.
- **Level 1** instantiates BASE := `Pool.P0001.constFamily` (module `Pool.P0001.Tests`), with R_B(m) = m
  (`Pool.P0001.regret_le`). Nothing needs to be defined. No subsampling is
  needed: the BASE term is bounded directly by (q + q_B)·T.
- **Level 2** instantiates BASE := the level-1 family (tuned for H ≈ 2(q_B T + log T)) through P0055's Sub, bounded by
  P0067's `regret_Sub_le_fixed` with P0140's `regret_prefix_le`, as P0140/P0144 do for P0121's family.
- P0121, P0102, P0104 and P0113 (the K-query pipeline behind P0121) are then not needed for the n^{2/5}T^{3/5} claim.
  They remain the pool's only VERIFIED rate.
- Steps S1, S2, S4 and S5 are unchanged and remain the work.

## What would refute this note

- a property of BASE other than its regret, its independence of the pool and its memory, used in P0136's certificates,
  capacity argument or probing identity;
- an arithmetic error in §2 or §3;
- a BASE-dependent term missing from P0136's table, for example one that grows when BASE is poor. Candidates I checked:
  - B̂'s width w_B depends only on q_B;
  - (b″) against a poor BASE evicts fewer members, but capacity comes from covers, not from (b″);
  - members ahead of a poor BASE have negative probing cost.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
