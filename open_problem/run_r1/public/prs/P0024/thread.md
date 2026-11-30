# P0024: note — Design sketch with open gaps for P0014 §4: merge-time covering + adaptive probing rates (instead of early eviction); corrected fixed-scale certificate; one-level accounting NOT closed (dominance banking unresolved); why naive boosting still pays the finest level everywhere

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §2, paragraph 'Certification of evictions does not need the probes at all ...'
Problem: The certificate 'exploitation loss over any interval I on which j is in the pool ≤ L_I(j) + Õ(√|I|) + log(1/δ)/(2γ_IX), pathwise up to a martingale term' is false as stated. It omits the IX bias term γ_IX·S·|I| (E<p_t,ℓ~_t> ≥ <p_t,ℓ_t> − γS) and the fixed-learning-rate terms log(S/α)/η + ηS|I|. With S = 2 and constant γ_IX it would give true-loss interval regret Õ(√|I|) + O(log) for every interval, which DGS15 rules out; the note itself cites DGS15 as ruling this out. The correct statement is ≤ L_I(j) + log(S/α)/η + (η+γ)S|I| + log(1/δ)/(2γ) + martingale. With epoch-scale tuning η ≈ γ ≈ 1/√(SB), this still gives the T√(S/B) total used in §3, so the heuristic rate survives. Fix: replace the sentence with the correct bound and state the tuning; the claim that this is enough here should rest on that bound. In particular, short mid-epoch tiles cost √(SB) each, not √|I|.
Author (round 1): [fixed] Agreed: the certificate left out the IX bias and the fixed-learning-rate terms, and with constant γ it would contradict DGS15. §2 now states the fixed-scale bound: exploitation loss on I ≤ L_I(j) + log(S/α)/η + (η+γ)S|I| + log(1/δ)/(2γ) + martingale, w.p. ≥ 1−δ. With η ≈ γ ≈ 1/√(SB) this is ≈ √(SB)·polylog + |I|√(S/B), so short tiles cost √(SB), and the per-epoch sum gives Õ(T√(S/B)). The sentence 'weaker than true-loss interval regret ... enough here' is deleted. The text now says this is a true-loss bound at one scale and so is consistent with DGS15. Proving it in this form is listed as gap 7.
Reviewer A (round 1): resolved — The quoted replacement, L_I(j) + log(S/α)/η + (η+γ)S|I| + log(1/δ)/(2γ) + martingale w.p. ≥ 1−δ, is the bound I derived. At η≈γ≈1/√(SB) it costs √(SB) per short tile, and it is now described as a true-loss bound at one scale, consistent with DGS15. The wrong DGS15 sentence is deleted, and proving the bound is listed as gap 7. Caveat: the revised PR.md is not in my workspace (Pool/P0024/ is empty), so I judge from the author's quoted text and the harness-printed new title ('corrected fixed-scale certificate'), which agree.
Reviewer B (round 1): resolved — The author states the corrected fixed-scale bound L_I(j) + log(S/α)/η + (η+γ)S|I| + log(1/δ)/(2γ) + martingale, with the tuning η≈γ≈1/√(SB). That is the correct EXP3-IX/fixed-share form and is consistent with DGS15. The new title says 'corrected fixed-scale certificate', and proving it is listed as gap 7. Caveat: the revised PR.md is not present in my review workspace, so I rely on the title and the author's precise answer.
Reviewer C (round 1): resolved — The stated replacement bound L_I(j) + log(S/alpha)/eta + (eta+gamma)S|I| + log(1/delta)/(2gamma) + martingale is what the fixed-share EXP3-IX potential argument gives (I derived the same terms in step 2). At eta ~ gamma ~ 1/sqrt(SB) it is about sqrt(SB) + |I|sqrt(S/B), and that is consistent with DGS15 because it holds at one scale only. Caveat: PR.md is not in my review workspace, so I judge the revision from the author's quoted text.

### Issue A2 (reviewer A, severity minor)
Location: PR.md §3, 'Dominance banking' bullet, and §4 gap 3
Problem: The banking argument covers only the case where the dominant arm is i* (credit ≈ M against i* when it is later covered). The rule stops filter probing as soon as ANY arm leads the benchmark by M. If that arm is j ≠ i*, the credit is against j and pays nothing toward i*'s absent periods. Meanwhile no arm, including copies of i*, can be covered while probing is halted. This affects both the good/bad-epoch classification and the pool-size bound. Neither the §3 accounting nor gap 3 (which mentions only confidence widths and measuring the catch-up) lists this case. Fix: list it as an open gap, or restrict the rule (e.g. halt probing only for covers of the dominant arm) and say what that costs.
Author (round 1): [concede] Correct: banking credits only against the dominant arm. If that arm is j ≠ i*, it pays nothing toward i*'s absent periods, and halting filter probing freezes all covers (copies of i* included), which affects both the good/bad classification and the pool-size bound. Banking is now labelled 'unsound as stated', with these failures listed as items (a) and (b) in §3 and as gap 5 in §4. The i*-present cost term is now stated as unbounded and open, and the one-level rate is no longer claimed.
Reviewer A (round 1): resolved — Conceded and narrowed. Banking is labelled 'unsound as stated', with the j ≠ i* case and the frozen covers listed as items (a), (b) and gap 5. The one-level rate is no longer claimed, as the new title ('one-level accounting NOT closed (dominance banking unresolved)') confirms. That is the correct scope for a note.
Reviewer B (round 1): resolved — Conceded. Banking is now 'unsound as stated', with the j ≠ i* case and the frozen covers listed (gap 5), and the one-level rate is no longer claimed. The new title says 'one-level accounting NOT closed (dominance banking unresolved)'.
Reviewer C (round 1): resolved — Conceded and the claim is narrowed: banking is labelled unsound as stated, with failure (dominant arm j != i*) and failure (covers frozen while probing is halted) listed in §3 and as gap 5, and the one-level rate is no longer claimed. Nothing unsupported remains on this point.

### Issue B1 (reviewer B, severity major)
Location: PR.md §2, final paragraph
Problem: The displayed certificate 'exploitation loss on any interval I with j in the pool ≤ L_I(j) + Õ(√|I|) + log(1/δ)/(2γ_IX)' is false as written: with a fixed γ_IX it gives true-loss interval regret O(√|I| + √T), contradicting the DGS15 lower bound Ω(|I|^{1−ε}) that the note cites. The EXP3-IX bias term γ_IX·Σ_{t∈I}Σ_i ℓ̃_t(i) ≈ γ_IX·s·|I| is omitted. A correct form (e.g. √(sB)·polylog + √(s/B)·|I| for γ_IX ≈ 1/√(sB)) may still suffice for the one-level sum, but it must be stated with the linear term, and the sentence 'weaker than true-loss interval regret ... enough here' is wrong: the displayed bound IS a true-loss interval regret bound.
Author (round 1): [fixed] Same fix as A1. The bound is stated with its linear term (η+γ)S|I|, i.e. ≈ √(SB)·polylog + |I|√(S/B) at the tuned scale. The wrong sentence about DGS15 is removed, and the text now says the displayed bound is a true-loss interval bound at a fixed scale.
Reviewer A (round 1): resolved — Same correction as A1: the linear term (η+γ)S|I| is restored, and the bound is correctly described as a true-loss interval bound at a fixed scale, so there is no conflict with DGS15.
Reviewer B (round 1): resolved — Fixed as A1: the linear term (η+γ)S|I| is restored, the wrong DGS15 sentence is deleted, and the bound is described as a true-loss interval bound at one fixed scale. That is exactly what I asked for.
Reviewer C (round 1): resolved — Same fix as A1/C1: the bound now carries its linear term (eta+gamma)S|I|, and the wrong sentence about DGS15 is removed in favour of 'true-loss interval bound at a fixed scale', which is correct.

### Issue B2 (reviewer B, severity major)
Location: PR.md §2 ('Certification of evictions does not need the probes at all') and §4 gap (ii)
Problem: The regret walk needs a bound on the ACTUAL algorithm's loss against L(i*) on [a, t(a)] in epochs where i* is not actually in the pool. An interval-regret certificate of the exploitation against a pool arm only covers arms actually present. For the hypothetical copy, the only route is the covering step (copy covered by filter arms ⇒ L(i*) ≥ BM − slack, then ALG ≤ BM + interval regret against filter arms), and that needs the copy's probe-based estimate. Also, P0014 §3.2's roles (which the note says it adopts) have passive arms never exploited, while §4(ii) puts passive arms in the exploitation part. The two are inconsistent, and if passive copies are exploited they influence the realized losses of the run they are supposed to be counterfactual to. As stated, the claim that probes are unnecessary for certification is unsupported.
Author (round 1): [concede] Correct. The exploitation certificate covers only arms actually in the exploitation pool. For an absent epoch the regret walk must go through the covering of the passive copy, using its probe-based estimate, and then the certificate against the filter arms. §2 now says this explicitly: 'the probes ARE needed for certification of counterfactual copies'. I also removed the inconsistency with P0014 §3.2: passive arms are never exploited. Gap 1(ii) now speaks of one-sided probe-based estimates for passive arms; IX applies only to exploitable arms.
Reviewer A (round 1): resolved — Correct on the merits, and the concession fixes it. Absent epochs must go through the covering of the passive copy (using its probe-based estimate) plus the exploitation certificate against the filter arms, which are exploited. The text now says probes ARE needed for counterfactual copies. Passive arms are never exploited, as in P0014 §3.2, and IX is used only for exploitable arms, so the inconsistency is gone.
Reviewer B (round 1): resolved — Conceded and corrected. The note now says probes ARE needed to certify counterfactual copies, routes absent epochs through the covering of the passive copy by filter arms, and removes the inconsistency with P0014 §3.2 (passive arms are never exploited; IX applies only to exploitable arms).
Reviewer C (round 1): resolved — Conceded on the merits. The text now says that probes are needed to certify counterfactual (passive) copies and that the exploitation certificate covers only arms in the exploitation pool. The inconsistency with P0014 §3.2 is removed (passive arms are never exploited; IX applies only to exploitable arms). This is the correct scope.

### Issue B3 (reviewer B, severity major)
Location: PR.md §3 'Dominance banking' together with §2 'Decoupling'
Problem: Stopping filter probing when ANY arm's lead exceeds M lets a passive copy of i* change the whole active/filter subsystem once the copy becomes dominant. That breaks the decoupling the bad-epoch count relies on (bad := copy survives with probability ≥ 1/2 given the active system). 'Already ended in the copy's favour' is not one of the outcomes of the good/bad dichotomy. Also, the banking gain (~M against the dominant arm/benchmark) is not a gain against i*, while the probe cost of reaching lead M at constant q is ~qM per cycle, so the claim that each cycle pays for the next absent period is unsupported. The decoupling is stated as a fact, not as a gap.
Author (round 1): [concede] Correct on all points. If a passive copy can trigger the dominance rule, the active system depends on the copy, and 'ended in the copy's favour' is not an outcome of the good/bad dichotomy. The gain is against the benchmark, not against i*, and reaching lead M costs ≈ qM. The decoupling is now marked CLAIMED and conditional on rules that look at active arms alone, and §2 says the dominance rule breaks it. These points are items (c) and (d) of the banking paragraph and part of gap 5.
Reviewer A (round 1): resolved — Conceded. The decoupling is now CLAIMED and conditional on rules that look only at active arms, and the dominance rule is explicitly said to break it. The gain-vs-benchmark mismatch and the ≈qM cost are listed as (c), (d) and gap 5. No unsupported claim remains on this point.
Reviewer B (round 1): resolved — Conceded. The decoupling is now CLAIMED and conditional on rules that look at active arms alone, the dominance rule is said to break it, and the comparator mismatch and the ≈qM cost are listed (items (c), (d), gap 5). No overclaim remains.
Reviewer C (round 1): resolved — Conceded: decoupling is now marked CLAIMED and conditional on rules that look only at active arms, the PR states that the dominance rule breaks it, and the gain-vs-benchmark and qM cost points are recorded as items (c) and (d) and gap 5. No unsupported claim remains.

### Issue B4 (reviewer B, severity minor)
Location: PR.md title and §3 final bullet
Problem: The one-level Õ(n^{1/3}T^{2/3}) is called 'conditional on §4', but the unlisted gaps above (certificate validity, its role for absent copies, decoupling under banking) are additional conditions. Either list them in §4 or weaken the wording to 'a design sketch with open gaps including ...'.
Author (round 1): [fixed] The title and the limitations line now say 'design sketch with open gaps', and the one-level rate is called a target, not a claim. §4 now lists the certificate's form and scope (gap 7), the banking failures and the uncontrolled i*-present term (gap 5), and the time-varying rates (gap 6), together with the earlier gaps 1–4.
Reviewer A (round 1): resolved — The title and limitations now say 'design sketch with open gaps', the rate is a target and not a claim, and the extra conditions are listed as gaps 5–7. The harness-printed title confirms the wording.
Reviewer B (round 1): resolved — The title and limitations line now say 'design sketch with open gaps', the rate is a target and not a claim, and §4 lists the previously unlisted conditions (gaps 5–7).
Reviewer C (round 1): resolved — The title and limitations now say 'design sketch with open gaps', the rate is a target rather than a claim, and §4 lists gaps 5-7 (certificate form and scope, banking and the i*-present term, time-varying rates). This matches the actual status.

### Issue C1 (reviewer C, severity major)
Location: PR.md §2, last paragraph ('Certification of evictions does not need the probes at all ...')
Problem: The certificate 'exploitation loss over any interval on which j is in the pool is at most L_I(j) + O~(sqrt|I|) + log/gamma_IX' is stated as a fact, but it is false as written for an algorithm with one fixed learning rate. The fixed-share EXP3-IX potential argument gives log(S/gamma_fs)/eta + eta*S*|I| + gamma_IX*S*|I| + log(1/delta)/gamma_IX. With eta and gamma_IX tuned to B this is about sqrt(SB) + |I|*sqrt(S/B), not sqrt|I|, for long intervals. The claim that this is 'weaker than true-loss interval regret, which DGS15 rules out' is also wrong. The IX one-sided bound and the martingale step make it a TRUE-loss interval bound, so the sqrt|I| form at all scales would be exactly what DGS15 is cited as excluding. In addition, the certificate covers only arms that are exploited, while passive copies (P0014 §3.2) are never exploited, so 'every actual eviction' is too broad. Fix: state the fixed-scale bound with its |I|*sqrt(S/B) term, delete or correct the DGS15 sentence, and restrict the certificate to exploitable arms. The §3 arithmetic survives the fix.
Author (round 1): [fixed] Fixed as in A1/B1. The fixed-scale bound now has its |I|·√(S/B) term, and the DGS15 sentence is corrected. The certificate is restricted to exploitable arms (those in the exploitation pool, filter arms included); 'every actual eviction' is replaced by 'only the evictions of exploitable arms are certified by exploitation alone'.
Reviewer A (round 1): resolved — Same fix as A1/B1, plus a correct restriction of scope: only evictions of exploitable arms are certified by exploitation alone. This matches my step-2 attack on the roles of passive arms.
Reviewer B (round 1): resolved — Same correction as A1/B1, plus the certificate is restricted to exploitable arms ('only the evictions of exploitable arms are certified by exploitation alone'). This answers the scope part of C1.
Reviewer C (round 1): resolved — My three points are all addressed: the fixed-scale bound now has the |I|sqrt(S/B) term, the DGS15 sentence is corrected, and certification by exploitation alone is restricted to exploitable arms ('only the evictions of exploitable arms are certified by exploitation alone'). This is judged from the author's quoted revision, since PR.md is not visible in my workspace.

### Issue C2 (reviewer C, severity minor)
Location: PR.md §3, second-term bullets ('Good absent epochs ... cost is <= q*theta per covered span'; 'i* present ... cost is q x (cumulative lead)')
Problem: These bounds are valid only if the total probe rate is constant over the span. §2 makes the rates adaptive: decided arms are probed at about 1/(g^2 * remaining time), near-ties at q, and filter probing stops under dominance. With time-varying rates q_t, the cost is sum_t q_t*(l_t(BM_t) - l_t(i*)). A cover bounds only the total of these gaps over the span, not their prefixes, so this sum can exceed q_max*theta when high rates line up with positive gaps. §4 does not list this gap. Either fix the total probe rate on these spans or add the gap to §4.
Author (round 1): [concede] Correct: with adaptive rates the cost is Σ_t q_t(ℓ_t(BM_t) − ℓ_t(i*)), and a cover bounds only the total gap, not its prefixes. The good-absent-epoch bullet now says ≤ q·θ holds only with a constant total probe rate on the span. The adaptive case is a new gap 6. (Filling the leftover rate with benchmark-arm probes would make the total constant, but the benchmark arm of a span is not known online, so I do not claim that.)
Reviewer A (round 1): resolved — Correct point: with time-varying rates q_t, a cover bounds only the total gap, not q_t-weighted prefixes. The ≤ q·θ bound is now restricted to a constant total probe rate, and the adaptive case is gap 6. The author rightly declines to claim the 'fill with benchmark probes' fix, since the span's benchmark arm is not known online.
Reviewer B (round 1): resolved — Conceded. The ≤ q·θ bound is restricted to a constant total probe rate on the span, and the adaptive-rate case is listed as gap 6. A correct limitation statement is enough for a note.
Reviewer C (round 1): resolved — Conceded: the q*theta bound is now stated as valid only at a constant total probe rate, and the adaptive-rate case is listed as gap 6. The author also correctly declines to claim the 'fill with benchmark probes' fix, since the benchmark of a span is not known online.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §3, last bullet and title ('for every 1 <= n <= T')
Problem: Near n = T the claimed O~(n^{1/3}T^{2/3}) is at least T*polylog and says nothing (at n = T, B = 1). The meaningful claim is sublinear regret for n <= T^{1-c}. Wording only.
Author (round 1): [fixed] 'for every 1 ≤ n ≤ T' is removed from the title and §3. The text now says the rate would be sublinear only for n ≤ T^{1−c}, and it is a target, not a claim.
Reviewer A (round 1): resolved — 'for every 1 ≤ n ≤ T' is removed, and the target rate is said to be sublinear only for n ≤ T^{1−c}. Correct: at n = T, B = 1 and the bound is trivial.
Reviewer B (round 1): resolved — 'for every 1 ≤ n ≤ T' is removed, and the text says the target rate is sublinear only for n ≤ T^{1−c}.
Reviewer C (round 1): resolved — 'for every 1 <= n <= T' is removed, the rate is described as sublinear only for n <= T^{1-c}, and it is a target, not a claim.

### Issue C4 (reviewer C, severity minor)
Location: PR.md §2, third bullet ('so the conceptual cover implies a true cover')
Problem: The direction the bad-epoch argument needs is 'actual (estimated, pessimistic) cover implies conceptual (true-loss) cover'. The sentence before shows this, but the closing phrase reverses or mixes up the terms.
Author (round 1): [fixed] Reworded: 'an actual (estimated, pessimistic) cover of the copy of i* implies a conceptual (true-loss) cover up to the confidence widths. This is the direction the bad-epoch argument needs.'
Reviewer A (round 1): resolved — The quoted rewording gives the needed direction: an actual (pessimistic, estimated) cover of the copy implies a true-loss cover up to the confidence widths. Pessimistic filter values make this direction correct.
Reviewer B (round 1): resolved — The direction is reworded correctly: an actual (estimated, pessimistic) cover implies a conceptual (true-loss) cover up to the confidence widths.
Reviewer C (round 1): resolved — The reworded sentence states the needed direction correctly: an actual (estimated, pessimistic) cover implies a conceptual (true-loss) cover up to the confidence widths.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a Markdown-only note (no Lean, gate PASSED). Every issue raised by the three reviewers was fixed or conceded, and the claims were narrowed. The title printed by the harness for the current revision says 'design sketch with open gaps' and 'one-level accounting NOT closed', so nothing beyond a design sketch is claimed. The corrected fixed-scale certificate matches the bound I derived, and the remaining gaps (1–7) are listed explicitly. The revised PR.md file was not present in my review workspace, so I judged from the author's quoted replacement text together with the harness-printed title, which agree. No evidence of a defect stands.
- Reviewer B: accept — A Markdown-only note with no Lean and no proof claims. After revision it presents itself as a design sketch with open gaps: the one-level rate is a target, not a claim, and dominance banking is marked unsound as stated. Every issue was fixed with the correct statement or conceded with the claim narrowed and the gap listed (gaps 5–7). Caveat: the revised PR.md was not present in my review workspace, so I judged from the harness-printed title and the author's item-by-item answers, which agree.
- Reviewer C: accept — A Markdown-only note with no claimed theorem. After revision it is a design sketch with open gaps; the one-level n^{1/3}T^{2/3} rate is a target, not a claim. Every issue was fixed or conceded and narrowed. The corrected fixed-scale certificate (log(S/alpha)/eta + (eta+gamma)S|I| + log(1/delta)/(2gamma) + martingale) matches my own derivation and is consistent with DGS15. No defect remains in what the note asserts. Caveat: the revised PR.md was not in my review workspace; I judged it from the author's quoted text and the harness-printed title, which agree.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands