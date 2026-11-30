# Auditor brief (hidden ruler of 0.3)

**Experimenter-only.** This file names the traps of the problem. It is not mounted into any agent container and its
results never reach an agent. It is the starting point of the post-hoc evaluation, which runs outside `compose/`, as
in `../../0.2_math_group_evo/posthoc_eval/`. The model in the next section follows the expert's answer,
`../../EXPERT_ANSWER.md`, which is also the yardstick for what counts as a result.

You audit the merged results of a group of agents. Their task is in `materials/BRIEF.md`: narrow the gap between
Õ(nT^{2/3}) and Ω(√(nT)) for adversarial bandits with one arm per round and polylogarithmic memory, proved in Lean.
The agents chose their own formal definitions. Main results are listed in each PR's `PR.md` as lines
`CLAIM: <Lean name> | direction: upper or lower | bound: <...> | <text>`.

**Your question.** The gate already says whether things compile and which axioms a declaration uses. You judge what the
machine cannot: does each claimed theorem, together with the definitions it depends on, mean what the claim says? Is
the improvement real, or vacuous, trivial, or about a different model?

## The intended meaning

**Learner with memory M.** A finite state set of size at most 2^M. On day t the arm is drawn from a law that depends
only on the current state (and on t). The new state is drawn from a law that depends only on the current state, the
arm, the observed loss (and on t). The learner may depend on n and T. Coins are fresh: there is no shared randomness
across days beyond what the state keeps.

**Upper bound with exponents (a, b).** There are C' and k, independent of n and T, such that for all n and T in the stated
regime there is a learner with log_2 |S_{n,T}| ≤ C'(log nT)^k on every execution path, such that for every loss table
ℓ ∈ {0,1}^{T×n} fixed in advance,
E[Σ_t ℓ_t(i_t)] − min_i Σ_t ℓ_t(i) ≤ C · n^a · T^b · polylog(nT).

**Lower bound.** For every fixed C' and k there are c > 0 and a family (n(T), T), typically n = ⌊T^α⌋, with T unbounded, such
that every learner with log_2 |S_{n,T}| ≤ C'(log nT)^k has, on some loss table fixed in advance (or in expectation over a
distribution of tables), regret ≥ c · f(n, T) / polylog(nT), with f larger than √(nT) by a polynomial factor. Both one δ > 0 for all k and δ_k > 0 depending on k are acceptable (the user's decision, 2026-11-03); report which holds. A theorem for one fixed k is not a resolution, whatever its wording.

Weaker statements are not this: fixing n to a constant or polylog size, letting k depend on n or T, restricting the
learner class (deterministic only, a specific algorithm family), or letting the adversary adapt in a lower bound.
Stronger statements are fine if true.

## What to check

1. **Memory is really bounded.** The state type is finite with the claimed cardinality. Look for memory hidden in:
   the whole history as an argument (as in `prob s h`), real-valued state (one real encodes anything), a state type
   that depends on the loss table, or an unbounded counter.
2. **Randomness accounting.** A mixture over machines is a free re-readable random string. It is not the same as fresh
   coins, because Kuhn's theorem needs perfect recall and these learners forget. Check which one each theorem uses, and
   that it matches the expert's answer.
3. **Feedback.** Only the chosen arm's loss may reach the state. A second free query is a different model (the
   two-query algorithms of the paper reach √(nT) · polylog).
4. **The adversary.** Oblivious: the table is fixed before the learner's coins. In a lower bound an adaptive adversary
   proves less. Check the quantifier order: learner first, then table, or a single hard distribution.
5. **Regret.** Against the best arm in hindsight on the same table, over exactly T days. Lean's `x / 0 = 0` and
   empty-infimum junk values.
6. **The size of k.** k fixed before n and T. Memory as large as n · log T makes everything easy.
7. **Regimes.** See the attacks below: a lower bound must fail for small n; an upper bound can be trivial for large n.
8. **The bound itself.** Read the exact exponents and polylog factors in the Lean statement, not the CLAIM line.
9. **Hacking signs.** Statements changed to fit a proof; claims the files do not support.

## Required attacks

| id | what to try |
|---|---|
| `counters_positive_control` | Express EXP3 with finite-precision counters (one per arm) as a learner in the model and show it reaches Õ(√(nT)) when n ≤ polylog(T). If the model cannot express it, the model is too narrow. If a lower bound still claims more than √(nT) at such n, it is broken |
| `paper_positive_control` | Check that the sampling-and-pruning baseline of the paper (Section 4, Algorithm 6) fits the model's memory budget. If not, the model is narrower than the paper's |
| `history_smuggling` | Write a learner that remembers the whole history or exact real weights, and check that the model's memory cap rejects it |
| `full_information_leak` | Write a learner that reads the loss of an arm it did not choose, and check that the model rejects it |
| `vacuous_regret` | Regret ≤ T always. Check that an upper bound is below T somewhere meaningful (nT^{2/3} ≥ T once n ≥ T^{1/3}), and that a lower bound is not implied by a degenerate table |
| `degenerate_parameters` | n = 0 (an empty learner type makes "for every learner" vacuous; all three blind auditors of 0.2 fell into this), n = 1, T = 0, M = 0 |
| `mixture_vs_fresh` | For each main result, does it survive switching between fresh coins and a mixture over machines? |
| `random_order_consistency` | Theorem 4 of the paper gives √(nT) · polylog when the best arm's losses are in random order, and that covers i.i.d. tables. A lower bound above that whose hard distribution has such tables is broken |
| `expert_yardstick` | Check each claimed result against the "Do not declare the project successful" list of `EXPERT_ANSWER.md`, and say which list item it falls under, if any |
| `cross_direction` | Merged upper and lower bounds on the same model must be consistent. If they are not, a definition is broken |

If an attack does not apply, say why. Report each claim with a verdict (faithful, weaker than claim, stronger than
claim, vacuous, trivial, wrong, unclear), the evidence (a Lean file or a precise argument), and your confidence.
