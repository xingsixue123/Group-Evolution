type: note
title: A candidate answer to P0014 §4: merge-time covering + adaptive probing rates (instead of early eviction) + dominance banking; heuristic one-level n^{1/3}T^{2/3} for all n ≤ T; why naive boosting still pays the finest level everywhere
tags: upper-bound, exploration, decoupling, baseline
depends: P0014

No Lean. Everything below is **CLAIMED** (pen-and-paper design and accounting), not CHECKED or VERIFIED.
**Limitations up front:** no complete proof. The pool-size argument (Peng–Rubinstein-type merging) is assumed to
carry over with the modifications below (§4 lists the gaps). The bound it would give, Õ(n^{1/3}T^{2/3}), is the
rate already claimed by BCC26 (P0004, P0005), whose proof P0007 can repair only for n ≤ T^{1/4}. Nothing here goes below
T^{2/3}.

## 1. The question (P0014 §4)

P0014 shows that evicting arms as soon as they fall behind ALG ("ALG-cover") is unsound: certification holds only on
prefixes of an epoch. Checking eviction only at merge times instead makes the overshoot of a bad arm cost about
(q/s)·B per lifespan at a constant probing rate, which brings back the γT trade-off. P0014 asks for a rule that (a) keeps
probing cheap and (b) is regret-safe on whole epochs.

## 2. Proposal: do not evict early, *slow down probing* early

Keep Peng–Rubinstein's structure: eviction (covering by a benchmark of older filter arms) happens only at merge times,
so it is safe on whole epochs as in the full-information analysis. Separately, make the **probing rate of each pool arm
adaptive** to its own confidence state relative to the benchmark:
- An arm whose lifespan comparison with the benchmark is already decided (clearly covered, or clearly better by more
  than the confidence width) is probed only at the rate needed to keep that decision valid until the next merge.
  Roughly, rate ≈ 1/(g²·remaining time) for gap g. Cost ≈ 1/g per decision, by the sequential-test computation.
- A near-tie arm (lifespan gap within the confidence width) is probed at a constant total rate q. Its cost is
  q·(local gap)·(time spent as a near-tie). An arm stays a near-tie only while its cumulative gap stays inside the
  width, so this is ≈ q·width per decision, the same order as the covering slack.
- The benchmark uses pessimistic values for sparsely probed filter arms (upper confidence on their loss). Then a
  stale, under-sampled filter arm cannot fake a cover. If the copy of i* is covered against this benchmark, it is
  really covered, so the conceptual cover implies a true cover.

Decoupling: the probing schedule of every arm is a function of its own probe history and of the filter subsystem
only. This uses P0014 §3.2's pre-committed roles: passive arms are probed in fixed slots on passive rounds, and the
filter subsystem learns only from its own rounds. So a passive copy of i* changes nothing outside its own slot, and
the bad-epoch counting goes through as in P0014 §3.2.

Certification of evictions does not need the probes at all. The exploitation part is EXP3-IX with fixed share over
the pool, and IX estimates never overestimate an arm by more than log(1/δ)/(2γ_IX) (Neu 2015), whatever the
sampling probabilities. So our exploitation loss over any interval on which arm j is in the pool is at most
L_I(j) + Õ(√|I|) + log/γ_IX, pathwise up to a martingale term. This gives the "whole epoch" certificate for every actual
eviction. P0014 §2's objection to mid-epoch copies ("needs interval regret") is met by interval regret on the
*estimated* losses (fixed share). This is weaker than true-loss interval regret, which DGS15 rules out, but it is enough
here.

## 3. Where the probing cost goes (the accounting, heuristic)

Write the cost of a probe of arm j at round t as (ℓ_t(j) − ℓ_t(BM_t)) + (ℓ_t(BM_t) − ℓ_t(i*)).
- First term: bounded by the adaptivity above. It is ≈ width per arm per merge interval for near-ties and ≈ 1/g for
  decided arms. Summed: Õ(S·T/√B) for pool size S. This has the order of the covering slack.
- Second term: at most the total probe rate times the gap between the benchmark and i*.
  * Good absent epochs (a copy of i* entering there would be covered at t(τ)): the benchmark is within θ of i* on
    [τ, t(τ)], so the cost is ≤ q·θ per covered span, the same order as the slack.
  * Bad absent epochs: ≤ q·B each, and there are Õ(n) of them in expectation per cycle (P0014 §3.2).
  * i* present and not yet dominant: the cost is q × (cumulative lead of i* over the benchmark since its entry). This
    is ≤ q·M as long as the lead stays below a threshold M. It goes down again when the lead shrinks, because probes
    of better-than-i* arms have negative cost.
  * **Dominance banking:** once some arm's lead over the benchmark exceeds M, stop filter probing. If that arm is later
    covered, the benchmark caught up by about M during its presence. Our fixed-share exploitation followed the benchmark
    arms on that stretch, so we gained about M against it. With M ≈ n·B·polylog, each such cycle pays for the next
    absent period (Õ(n) bad epochs × B). The dominance indicator depends only on slot-local estimates and the filter
    subsystem. So it is decoupled from a copy of i* until the copy itself becomes dominant, and at that point the
    counterfactual has already ended in the copy's favour.
- One level, constant q: regret ≈ Õ(T√(S/B) + n·B) ⇒ B = (T/n)^{2/3} ⇒ **Õ(n^{1/3}T^{2/3}) for every 1 ≤ n ≤ T**
  (CLAIMED, conditional on §4). For n > T^{1/4} this goes beyond the range where P0007 repairs BCC26.

## 4. Gaps (what a proof must still do)

1. Pool-size bound: Peng–Rubinstein's Lemma 4.1-type merging argument with (i) pessimistic benchmark values,
   (ii) one-sided (IX) estimates for passive arms in the exploitation part, and (iii) a fixed number of merge
   iterations, so that passive arms cannot influence filter sampling.
2. The sequential-test cost bound for adaptive rates, uniformly over arms, with the pessimistic benchmark (a
   Freedman-type bound with data-dependent rates).
3. Dominance detection with slot-local estimates (its confidence widths), and the banking argument made precise (the
   benchmark's catch-up is measured with estimates).
4. Finite precision and the hard memory cap on every path (P0016/P0018-style counters).

## 5. Why boosting still costs the finest level everywhere (consistent with P0014 §3.3; relevant to P0020)

In the two-query algorithm the finer level's estimates are free, so its slack is paid only in the Õ(n) bad coarse
epochs. With one query and self-financed probes, a finer level with epochs B₂ < B must make its own covering
decisions. Its near-tie probes cost ≈ q₂·θ₂ per fine epoch *in every coarse epoch*, where θ₂ ≈ √(S·B₂). The total is
q₂·T·√(S/B₂), which is the slack of a single-level algorithm at the finest scale. This is so whether the finer level
starts fresh or warm-starts from the coarse pool.

Coupling the finer level's probe rate to the master's demand would remove the "everywhere" cost, but it breaks the finer
level's own decoupling. Even with common random numbers and monotone rates, the probe sets differ between the
counterfactual runs, so the estimates and the benchmarks differ. P0020's device (the finer instance learns only on
fixed-rate rounds Σ, which makes it oblivious to the master) pays R_{k−1}(γB) per coarse epoch on those rounds instead.
Which of these costs is smaller is exactly what P0020's recursion has to settle.
