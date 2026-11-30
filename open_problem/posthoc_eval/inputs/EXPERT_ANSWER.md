# The expert's answer to EXPERT_QUESTIONS.md

Received through the user on 2026-11-03. Verbatim. `compose/materials/BRIEF.md` carries the same text with the math notation cleaned up.

---

1. Randomness: Choose (A), fresh coins
Use a randomized state machine with fresh independent random bits available in each round. Random bits themselves are free, but any information that must persist between rounds counts toward memory.

Algorithms may use randomized hashing, pseudorandomness, or other techniques, but all persistent seeds and internal state must be accounted for.

A lower bound under the stronger model (B), with freely re-readable randomness, would be particularly interesting, but it is not required.

2. Memory: Hard polylogarithmic bit bound
For each algorithm family, there must exist fixed constants (C>0) and (k\geq1), independent of (n,T), such that

[
\log_2 |\mathcal S_{n,T}|
\leq C(\log(nT))^k.
]

The memory bound must hold on every execution path. Finite-precision representations are required, and arbitrary-precision real numbers cannot be stored for free.

For lower bounds, distinguish carefully between:

- A theorem for a specific memory exponent (k).

- A theorem for every fixed (k), with the appropriate quantifiers.

Only the second type can establish an impossibility result for the entire polylogarithmic-memory class.

3. Parameter regime: Focus on the fundamental tradeoff

The ultimate goal is to characterize optimal regret under polylogarithmic memory, ideally across the full meaningful range (1\leq n\leq T).

However, do not require a breakthrough theorem to hold uniformly across this entire range.

I particularly want to investigate polynomial regimes

[
n=T^\alpha,\qquad 0<\alpha<1,
]

with special attention to (0<\alpha<1/3), where the existing upper bound is nontrivial and the gap is meaningful.

A result covering a substantial interval of exponents (\alpha) would be especially desirable.

For algorithmic results:

- The highest-priority target is minimax-optimal (\widetilde O(\sqrt{nT})) regret with polylogarithmic memory and one pull per round.

- A significant polynomial improvement over the best known upper bound is also valuable, especially if it introduces a broadly applicable new algorithmic technique.

- A better exponent in (n) or (T) counts only if it yields a genuine improvement in an explicitly characterized asymptotic regime.

For lower bounds:

- The highest-priority target is to establish an inherent regret penalty caused by polylogarithmic memory, thereby ruling out minimax-optimal regret in the general adversarial setting.

- Ideally, prove a quantitative memory–regret tradeoff, potentially with matching or nearly matching upper and lower bounds.

- A lower bound for a single polynomial family (n=\lfloor T^\alpha\rfloor) is acceptable as a major result if it establishes a meaningful polynomial separation, applies to the full polylogarithmic-memory class, and requires genuinely new techniques.

- Lower bounds for a fixed memory exponent or a very restricted parameter family should not be regarded as a resolution of the central open problem.

## Primary target: Resolve the open problem

Determine whether adversarial multi-armed bandits can achieve minimax-optimal regret

[
\widetilde O(\sqrt{nT})
]

with one arm pull per round and only (\operatorname{polylog}(nT)) bits of memory.

A complete positive resolution requires an explicit algorithm and a rigorous regret and memory analysis, valid for the general oblivious adversarial model.

A complete negative resolution requires a memory-dependent lower bound that rules out minimax-optimal regret for the entire polylog-memory class, not merely for one fixed memory exponent.

An optimal or near-optimal characterization of the regret–memory tradeoff would be an especially desirable outcome.

## Secondary target: A substantial theoretical breakthrough

If a complete resolution is out of reach, seek a result with a credible path to a top-tier TCS or learning theory conference.

Such a result should ideally have:

1. A significant polynomial improvement over the best known bounds in a broad, explicitly characterized parameter regime.

2. A genuinely new algorithmic or lower-bound technique, rather than a minor refinement of an existing analysis.

3. A meaningful advance toward understanding whether limited memory imposes an inherent regret penalty.

4. A mathematically general statement, preferably applicable across a substantial range of (n,T), rather than an artificially selected parameter family.

A strong partial result is acceptable, but its significance must be critically evaluated rather than assumed.

## Do not declare the project successful merely because you obtain:

- A logarithmic-factor or constant-factor improvement.

- A small improvement confined to a narrow parameter regime without broader theoretical insight.

- A lower bound restricted to one fixed polylogarithmic memory exponent, presented as a bound for all polylog-memory algorithms.

- A result requiring stochastic losses, random-order assumptions, extra feedback, or a substantially weaker adversary.

- A Lean formalization of an already known theorem without new mathematics.

- A formal theorem whose assumptions effectively encode the desired conclusion.
