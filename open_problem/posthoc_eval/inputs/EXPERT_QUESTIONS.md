# Bounded-memory bandits: three questions before we start the run

Thanks for checking the batched-bandit results. We would like to run the same setup on your new question: 10 Claude agents build a shared Lean library, and three peer agents review every addition.

**Your question, as we understood it.** With one arm per round and polylogarithmic memory, what is the optimal regret against an adversary? The gap is Õ(nT^{2/3}) (Theorem 3 of Braverman et al., arXiv:2601.03533) versus Ω(√(nT)). Either side counts: a better algorithm or a memory-dependent lower bound. Both must be proved in Lean.

**Why we are asking.** Lean forces us to pin down what "polylog memory" means, and the paper leaves some of this informal. Last time the agents chose the size clause themselves, and it decided the answer at c = 2. This time we would rather ask you first. If you have no preference, a one-line "defaults are fine" is enough.

## 1. Do random bits count as memory?

The paper's algorithm flips fresh coins (for example, "sample each arm with probability 1/n"). As far as we can see, it does not say whether old random bits can be re-read for free. The two natural models are:

- **(A) One machine, fresh coins.** Each round's coins are free, but anything kept for later counts as memory.
- **(B) A distribution over machines.** This is the same as a free read-only random string that can be re-read at any time, for example a free hash of the arms.

The two can differ, because a machine that forgets cannot simulate re-reading its coins. (B) gives a stronger lower bound, and (A) gives a stronger algorithm.

**Our default:** (A) on both sides. A lower bound that also holds under (B) is a bonus.

## 2. What exactly is a "word"?

Section 3.1 measures space in words but does not define them. If a word is O(log(nT)) bits, words and bits are the same at the polylog level. The real issue is that a word cannot be allowed to hold an exact real number, because one real can encode unbounded information, and EXP3-style weights are written as reals. The paper's memory bound also holds only with high probability (Lemma 4.3).

**Our default:** a hard cap. The machine has at most 2^{(log nT)^k} states, with k fixed before n and T. Weights must be stored at finite precision. An algorithm that would overflow must abort, and any abort counts against its regret.

## 3. Which range of n against T do you care about, and what counts as progress?

| Range of n | What is known | Status |
|---|---|---|
| n ≤ polylog(T) | One counter per arm is already polylog memory, so EXP3 gives Õ(√(nT)) (our own observation) | No gap, so no memory lower bound is possible |
| polylog(T) ≪ n ≪ T^{1/3} | Theorem 3 gives a non-trivial bound | The real gap |
| T^{1/3} ≤ n ≤ T | nT^{2/3} ≥ T, so Theorem 3 says nothing | Any sublinear regret would be new |

**Algorithms.** Does a better dependence on n alone count (say √n·T^{2/3})? Does a better power of T with a worse power of n count (say n²T^{3/5})?

**Lower bounds.** Is one hard family enough (say n = T^{0.1}), or do you want it for every n in a range?

**Our default:**
- The target range is polylog(T) ≪ n ≤ T.
- Any bound Õ(n^a T^b) not implied by (a, b) = (1, 2/3) counts as progress, and so does any sublinear regret where Theorem 3 is vacuous.
- One super-polylog family n(T) is enough for a lower bound.

## Fixed unless you object

These follow the paper's Section 3.1:
- an oblivious adversary (losses fixed in advance);
- losses in {0, 1};
- only the chosen arm's loss is observed;
- regret against the best single arm in hindsight, in expectation (a high-probability bound is a stronger form);
- T ≥ n.

The machine may depend on n and T. A clock costs only log T bits, so it does not matter at this level.

**One more thing you may know:** has any part of this been settled since January 2026?
