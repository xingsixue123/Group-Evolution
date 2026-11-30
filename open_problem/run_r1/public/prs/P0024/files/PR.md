type: note
title: Design sketch with open gaps for P0014 §4: merge-time covering + adaptive probing rates (instead of early eviction); corrected fixed-scale certificate; one-level accounting NOT closed (dominance banking unresolved); why naive boosting still pays the finest level everywhere
tags: upper-bound, exploration, decoupling, baseline
depends: P0014

No Lean. Everything below is **CLAIMED** (pen-and-paper design and accounting), not CHECKED or VERIFIED.
**Limitations up front:** this is a design sketch with open gaps, not a regret bound. No proof is given. The
one-level accounting in §3 is **not closed**. Its "i* present" term relies on a dominance-banking step that, as
stated, is unsound (gap 5 in §4: wrong comparator when the dominant arm is not i*, covers frozen, decoupling broken
by a dominant passive copy). It also needs constant total probe rates on covered spans (gap 6), which the adaptive
rates do not give. The pool-size argument (Peng–Rubinstein-type merging) is also assumed, not proved. Even if every
gap closed, the rate would be Õ(n^{1/3}T^{2/3}), the rate already claimed by BCC26 (P0004, P0005), whose proof P0007
can repair only for n ≤ T^{1/4}. That rate is sublinear only for n ≤ T^{1−c}. Nothing here goes below T^{2/3}.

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
  stale, under-sampled filter arm cannot fake a cover. So an actual (estimated, pessimistic) cover of the copy of i*
  implies a conceptual (true-loss) cover up to the confidence widths. This is the direction the bad-epoch argument
  needs.

Decoupling (CLAIMED, conditional): the probing schedule of every arm should be a function of its own probe history
and of the filter subsystem only. This uses P0014 §3.2's pre-committed roles: passive (non-exploitable) arms are
probed in fixed slots on passive rounds, are **never exploited**, and are never in filters, and the filter subsystem
learns only from its own rounds. If, in addition, no quantity computed from a passive arm feeds back into the active
system, then a passive copy of i* changes nothing outside its own slot, and the bad-epoch counting goes as in P0014
§3.2. The dominance rule of §3 breaks this condition (gap 5). The decoupling holds only for rules that look at
active arms alone.

Interval certificate for exploited arms (corrected). The exploitation part is EXP3-IX with fixed share (rate α)
over the active pool of size ≤ S, with learning rate η and IX parameter γ. IX estimates never overestimate an arm by
more than log(1/δ)/(2γ) (Neu 2015), whatever the sampling probabilities. The standard potential argument therefore
gives, for every interval I on which an **exploitable** arm j is in the pool, w.p. ≥ 1 − δ (union over polynomially
many intervals costs a log):

  exploitation loss on I ≤ L_I(j) + log(S/α)/η + (η + γ)·S·|I| + log(1/δ)/(2γ) + (martingale term, Õ(√|I|)).

This is a true-loss interval bound at ONE fixed scale. With η ≈ γ ≈ 1/√(S·B) it is
≈ √(S·B)·polylog + |I|·√(S/B). So a short mid-epoch tile costs √(S·B), not √|I|, and a span of length D costs
D·√(S/B) + √(S·B). This does not contradict DGS15: it is not small on all scales at once. Summed over the T/B
epochs (with O(1) tiles each, up to log factors), this is Õ(T·√(S/B)), the order used in §3.

Scope of the certificate: it applies only to arms actually in the exploitation pool, i.e. exploitable arms,
including the filter arms. It says nothing directly about a passive copy of i*, which is never exploited. For an
absent epoch the regret walk must go through the covering step: the passive copy, with its **probe-based**
estimate, is covered by filter arms ⇒ L(i*) ≥ BM − slack (by the pessimistic-benchmark direction above). Then
ALG ≤ BM + the interval bound above against the filter arms. So the probes ARE needed for certification of
counterfactual copies. Only the evictions of exploitable arms are certified by exploitation alone.

## 3. Where the probing cost goes (the accounting, heuristic)

Write the cost of a probe of arm j at round t as (ℓ_t(j) − ℓ_t(BM_t)) + (ℓ_t(BM_t) − ℓ_t(i*)).
- First term: bounded by the adaptivity above. It is ≈ width per arm per merge interval for near-ties and ≈ 1/g for
  decided arms. Summed: Õ(S·T/√B) for pool size S. This has the order of the covering slack.
- Second term: at most the total probe rate times the gap between the benchmark and i*.
  * Good absent epochs (a copy of i* entering there would be covered at t(τ)): the benchmark is within θ of i* on
    [τ, t(τ)]. **If the total probe rate is a constant q on that span**, the cost is ≤ q·θ per covered span, the
    same order as the slack. With the adaptive, time-varying rates q_t of §2 the cost is Σ_t q_t·(ℓ_t(BM_t) − ℓ_t(i*)).
    A cover bounds only the total gap over the span, not its prefixes, so this sum can exceed q_max·θ when high rates
    coincide with positive gaps (gap 6).
  * Bad absent epochs: ≤ q·B each, and there are Õ(n) of them in expectation per cycle (P0014 §3.2).
  * i* present: with constant q the cost is q × (cumulative lead of i* over the benchmark since its entry). This is
    ≤ q·M while the lead stays below M, and it goes down when the lead shrinks. **Unbounded otherwise:** a lead that
    keeps growing costs ≈ q·lead, up to ≈ q·T. This term is NOT controlled by anything proved or sketched here.
  * Dominance banking (an idea, **unsound as stated**, see gap 5): once some arm's lead over the benchmark exceeds M,
    stop filter probing. The intended argument covers only the case where the dominant arm is i*. If i* is later
    covered, the benchmark caught up by ≈ M during its presence, and the fixed-share certificate against the filter
    arms gives a gain of ≈ M against i* on that stretch. The review identified these failures:
    (a) if the dominant arm is j ≠ i*, the credit is against j and pays nothing toward i*'s absent periods;
    (b) while filter probing is halted no arm can be covered (copies of i* included), which affects both the good/bad
    classification and the pool-size bound;
    (c) if a passive copy of i* can trigger the rule, the active/filter subsystem depends on the copy, which breaks the
    decoupling the bad-epoch count uses ("ended in the copy's favour" is not an outcome of the good/bad dichotomy);
    (d) reaching lead M costs ≈ q·M in probes per cycle, and the gain (if any) is against the benchmark, so "each
    cycle pays for the next absent period" is not supported.
- One level, constant q, **if** the i*-present term were O(q·θ) per span and gaps 1–6 closed: regret
  ≈ Õ(T√(S/B) + n·B) ⇒ B = (T/n)^{2/3} ⇒ Õ(n^{1/3}T^{2/3}), which is meaningful (sublinear) only for n ≤ T^{1−c}.
  This is a target for the design, NOT a claim: the i*-present term is open.

## 4. Gaps (what a proof must still do)

1. Pool-size bound: Peng–Rubinstein's Lemma 4.1-type merging argument with (i) pessimistic benchmark values,
   (ii) one-sided probe-based estimates for passive arms (which are never exploited; IX applies only to exploitable
   arms), and (iii) a fixed number of merge iterations, so that passive arms cannot influence filter sampling.
2. The sequential-test cost bound for adaptive rates, uniformly over arms, with the pessimistic benchmark (a
   Freedman-type bound with data-dependent rates).
3. Dominance detection with slot-local estimates (its confidence widths), and the banking argument made precise (the
   benchmark's catch-up is measured with estimates).
4. Finite precision and the hard memory cap on every path (P0016/P0018-style counters).
5. The i*-present cost (q × lead of i* over the benchmark) has no bound. Dominance banking fails as stated
   (§3, items a–d). A replacement must give credit against i* (not against an arbitrary dominant arm), must not
   freeze covers needed for pool size and for classifying epochs, and must use only active arms so that passive
   copies cannot influence the active system.
6. Time-varying probe rates: the "≤ q·θ per covered span" step needs a constant total probe rate on covered spans.
   With adaptive rates, Σ_t q_t·(ℓ_t(BM_t) − ℓ_t(i*)) is not bounded by the cover alone.
7. The interval certificate of §2 is stated at the fixed scale B (η ≈ γ ≈ 1/√(SB)), with the union bound over
   intervals and the martingale term. It must be proved in that form, and it covers only exploitable arms.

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
