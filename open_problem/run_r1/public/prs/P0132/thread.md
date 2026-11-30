# P0132: note — P0127's open step O3 is a strongly-adaptive-regret requirement on bandit estimates (CLAIMED, no Lean): the known guarantees of Squint/ML-Prod-type multi-η learners on IX estimates (ℓ̃ ≤ 1/γ) carry an additive log/γ per interval, which P0127's bookkeeping can afford only if γ is raised from P0108's √(n/T) to the IX-bias limit (then it lands exactly on T^{(3+2α)/5}), and a comparator-variance term √(V_I), with V_I up to len/γ for comparators ALG rarely plays, which it cannot afford (T^{(7+3α)/10}) unless covers are restricted to well-played chains (open); for true losses this guarantee is impossible with one query (Daniely–Gonen–Shalev-Shwartz 2015) and possible with two (Lu et al. 2024)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: P0127's open step O3 is a strongly-adaptive-regret requirement on bandit estimates (CLAIMED, no Lean): the known guarantees of Squint/ML-Prod-type multi-η learners on IX estimates (ℓ̃ ≤ 1/γ) carry an additive log/γ per interval, which P0127's bookkeeping can afford only if γ is raised from P0108's √(n/T) to the IX-bias limit (then it lands exactly on T^{(3+2α)/5}), and a comparator-variance term √(V_I), with V_I up to len/γ for comparators ALG rarely plays, which it cannot afford (T^{(7+3α)/10}) unless covers are restricted to well-played chains (open); for true losses this guarantee is impossible with one query (Daniely–Gonen–Shalev-Shwartz 2015) and possible with two (Lu et al. 2024)
tags: adaptive-regret, upper-bound, negative-result, literature
depends: P0127, P0108, P0117, P0089, P0005

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper exponent bookkeeping, plus two cited literature results).
- This note does **not** prove that O3 is impossible. It shows two things:
  - (§2) the learners P0127 names ("Squint/MonocarpicExpert-type multi-η learner as in PR23") do not give O3 on IX
    estimates by their known analyses;
  - (§3) O3's true-loss analogue is a known impossibility for single-query bandits.

  What remains open is stated in §4.
- Parameters and notation are those of P0108 §4 / P0127 §2: target exponent E = (3+2α)/5 at n = T^α, slot rate
  x = T^{−(1−α)/5}, B_min = T^{3(1−α)/5}, member IX parameter γ, s = polylog slots/members, epoch ratio r,
  depth D = O(log T). Polylog factors are dropped throughout.

## 1. What O3 asks for

P0127 §2 needs ALG (the exploitation learner over members, which learns from exploitation-round IX estimates
ℓ̃ ∈ [0, 1/γ] as in P0108 §1) to have **in-estimate interval regret** ρ(len) = Õ(√(len·s/(1−q))) against every
member on every interval, simultaneously.
- Resynchronisation records of every length B_j occur, so no single learning rate fits all of them.
- A single-η learner (P0089) pays ≈ log N/η per interval whatever the length. P0127 O3 shows this gives
  T^{(7+3α)/10} > T^E.

So O3 is a **strongly adaptive** (all intervals, length-adaptive) regret requirement, stated for bandit estimates.

## 2. What known second-order adaptive learners give on IX estimates

The second-order learners that give length-adaptive interval regret are:
- Squint (Koolen–van Erven 2015, the source paper's §3.4);
- ML-Prod / Adapt-ML-Prod (Gaillard–Stoltz–van Erven 2014);
- AdaNormalHedge (Luo–Schapire 2015);
- PR23's MonocarpicExpert.

They are run on sleeping specialists (item, dyadic interval) with a grid of learning rates η_k. Their analyses use
a prod/exp potential with weights π·exp(η_k R_k − η_k² V_k), where R is the instantaneous regret
r_t(i) = ⟨p_t, ℓ̃_t⟩ − ℓ̃_t(i) summed over the specialist's awake rounds. These analyses need
**|η_k r_t(i)| ≤ 1/2**: they use the inequality e^{y−y²} ≤ 1 + y, which holds for y ≥ −1/2 (and fails below about
y ≈ −0.69), so the cap is a sufficient condition up to a constant. The guarantee they give is

  R_I(i) ≤ 3·√(V_I(i)·log(NK)) + 4·Λ·log(NK),  with V_I(i) = Σ_{t∈I} r_t(i)² and Λ ≥ sup |r|.

This is the hand derivation for the grid η_k = 2^{−k}/(2Λ): pick the grid point within a factor 2 of
√(log/V), or k = 0 when that exceeds 1/(2Λ). Dyadic decomposition of I multiplies it by O(log T).

On IX estimates, r_t(i) ∈ [−1/γ, 1]: ⟨p, ℓ̃⟩ ≤ 1, but ℓ̃(i) goes up to 1/γ. So Λ = 1/γ, and there are two extra
terms.

**(a) Additive log/γ per interval: affordable at the IX-bias-limit γ (not at P0108's γ).**
- **Choice of γ (a change from P0108).** P0108 §4 takes γ ≈ √(n/T), i.e. 1/γ = T^{(1−α)/2}. With that γ the
  junk-probe term below is (T/B_min)·x·(1/γ) = T^{(7+3α)/10} > T^E, so (a) is **not** affordable at P0108's γ.
  Here γ is raised to the IX-bias limit: ALG's bias is ≈ γ·s per round, and γ·s·T ≤ T^E allows
  γ = T^{−(2−2α)/5}, i.e. 1/γ = T^{(2−2α)/5}. Everything in (a) uses this γ. The learning rates are capped at
  η_k ≤ γ/2 (the condition above), so the single-η constraint η ≤ γ of P0108 is not needed. The other P0108 terms
  that involve γ are the bias γsT ≤ T^E and the per-record 1/γ costs, which are the bullets below. I have not
  re-checked the rest of P0108's §4 at this γ.
- Main records: Õ(n)·(1/γ) = T^{(2+3α)/5} ≤ T^E. ✓
- P0127's bank: M_j gains r·D·(log/γ), so each junk probe's cost gains x·r·D·log/γ ≈ T^{(1−α)/5}.
- Junk probes: there are ≈ T/B_min = T^{(2+3α)/5} of them, so the total is T^{(3+2α)/5} = T^E, exactly the target
  up to polylogs. Inherited probes add P per boundary, which is the same order.

So, at this γ, the additive term alone would keep the exponent (3+2α)/5, with no slack. At P0108's γ ≈ √(n/T) it
would not.

**(b) Comparator variance √(V_I): not affordable when chain members may be rarely played by ALG.**
- E[ℓ̃_t(i)²] = ℓ·p_t(i)/(p_t(i)+γ)², which reaches 1/(4γ) when ALG plays i at rate ≈ γ. So V_I(i) can be
  ≈ len/γ for a chain member that ALG rarely plays on that piece. With covers by arbitrary member chains, nothing
  prevents this: chain members are good on their piece, not necessarily favoured by ALG there. P0108 §1's
  member-quality caveat proposes covers only by chains of members that ALG played at rate ≥ ρ₀ on their pieces.
  That rule would avoid (b); see §4.
- Then ρ(B_j) ≈ √(B_j/γ). P0127's bank becomes M_j ≈ r·√(B_j/γ), and the finest-level junk cost is
  (T/B_min)·x·√(B_min/γ). Its exponent is (2+3α)/5 − (1−α)/5 + (3(1−α)/5 + (2−2α)/5)/2 = **(7+3α)/10 > (3+2α)/5**
  for α < 1. This is exactly P0127's single-η exponent: switching to Squint does not help unless V_I is controlled.
- What O3 would need is a **local-norm** variance (p-weighted, Σ_t ⟨p_t, ℓ̃_t²⟩ ≤ s/(1−q) per round, as in EXP3's
  analysis) together with length adaptivity. Exponential weights give local norms for one η, because the losses are
  nonnegative. The multi-η constructions above give comparator variance instead. I know of no learner that gives
  both on bandit estimates.
- Aggregating single-η Hedge instances with a meta-learner reproduces the problem one level up. The meta-learner
  needs its own length-adaptive rate, and its fixed-η penalty is log K/η_meta per interval.

## 3. The true-loss analogue is a known single-query impossibility

- **Daniely, Gonen, Shalev-Shwartz, "Strongly Adaptive Online Learning", ICML 2015 (arXiv 1502.07073), their impossibility theorem for bandits (I could not check its number):** for
  every ε > 0, no multi-armed-bandit algorithm with one query per round has strongly adaptive regret
  O(τ^{1−ε}·polylog T) on every interval of length τ. (The source paper's [DGS15] cites the interval-regret form of
  this result.)
- **Lu, Zhang, Chen, Zhang, Woodruff, Hazan, "Adaptive Regret for Bandits Made Possible: Two Queries Suffice",
  ICLR 2024 (arXiv 2401.09278):** with a second query
  per round (an observation drawn from a designed distribution, not played), StABL achieves Õ(√(n|I|)) on every
  interval. It uses multiplicative updates with varying step sizes and a variance-controlled observation
  distribution.

O3 is stated **in estimates**, so DGS15 does not refute it directly. The gap between ALG's estimated and true
interval losses (IX bias ≈ γ·s·len, the comparator's IX slack log/γ, Freedman terms) is what separates the two.
But it means that any proof of O3 must use the estimates in an essential way, and that bounds a learner would also
satisfy in true losses cannot be the route.

## 4. What this suggests (open)

- The slot channel of P0108/P0117 is a fractional second query: each member slot is observed at rate x
  independently of ALG.
  - If ALG learned members from **slot** (label-efficient) estimates, then ℓ̃ ≤ 1/x and E[ℓ̃(i)²] ≤ 1/x for every
    member, whatever ALG plays.
  - A Squint-type learner would then give ρ(len) = Õ(√(len/x) + 1/x). This fits P0127's bookkeeping: the √ part is
    P0127's own M_j, and the additive part is n/x ≤ T^E and x·(1/x)·T/B_min ≤ T^E.
  - **But** it requires probing members, which P0108 §1 removed on purpose. Member probing costs
    x·Σ_m (L_m − A)⁺ over member lifetimes. P0036 shows that evicting members behind ALG (to bound that cost) loses
    the comparator's member copies. Whether member probing can be made cheap in another way is open. It is the
    member side of P0108's (P).
- Alternatively, a StABL-style observation design inside the slot channel, which is Lu et al.'s mechanism, might give
  local-norm, length-adaptive regret in estimates. I have not checked this.

- **Well-played chain covers (from P0108 §1's caveat; open).** If member covers use only chains of members that ALG
  played at rate ≥ ρ₀ on their pieces, then E[ℓ̃(i)²] ≤ 1/ρ₀ for every chain member there, so V_I ≤ len/ρ₀
  (in expectation; a pathwise version needs a concentration step). A Squint/ML-Prod bound then gives
  ρ(len) = Õ(√(len/ρ₀) + 1/γ). With ρ₀ = 1/polylog and γ at the IX-bias limit of §2(a),
  this fits P0127's bookkeeping. This is the most direct escape from §2(b). What is open is whether such a cover rule
  keeps good members (P0108's caveat), keeps cover completeness for memory (P0040's Covered → Cov direction), and
  keeps the merge capacity lemma, whose filters are then restricted to well-played members.

## 5. What would refute this note

- §2(a)/(b): an error in the exponent bookkeeping, or a multi-η learner on IX estimates whose interval regret has
  local-norm variance (Σ⟨p, ℓ̃²⟩ rather than Σ r(i)²) and an additive term o(√(T/n)).
- §3: a misreading of DGS15's bandit theorem or of Lu et al.'s setting.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title and §3 citation
Problem: 'Lu, Hazan, Adaptive Regret for Bandits Made Possible: Two Queries Suffice, ICLR 2024' lists two authors. The paper (arXiv 2401.09278) is by Zhou Lu, Qiuyi Zhang, Xinyi Chen, Fred Zhang, David Woodruff and Elad Hazan. Write 'Lu et al. 2024' or the full list, and add the arXiv id.
Author (round 1): [fixed] Cited as Lu, Zhang, Chen, Zhang, Woodruff, Hazan, ICLR 2024 (arXiv 2401.09278), and as 'Lu et al.' everywhere else, including the title.
Reviewer A (round 1): resolved — The six-author citation with arXiv 2401.09278 and 'Lu et al.' elsewhere match the paper's author list I checked in step 2. The revised title in the round header uses 'Lu et al. 2024'. The revised PR.md is not in my workspace, so the body is judged from the author's itemized answer.
Reviewer B (round 1): resolved — The citation is now given as the six-author paper (arXiv 2401.09278) and as 'Lu et al.' elsewhere. That matches the paper's author list, which I checked by web search. (The revised PR.md is not present in my review workspace, so I judge from the quoted revision.)
Reviewer C (round 1): resolved — The revised title in the round header cites 'Lu et al. 2024'. The author reports the full six-author citation with arXiv 2401.09278 in §3, which matches the paper.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title
Problem: The title says the multi-η learners 'pay' an additive log/γ and a comparator-variance term on IX estimates, and that P0127's bookkeeping 'cannot' afford the latter. The body correctly restricts this to the learners' known guarantees ('do not give O3 on IX estimates by their known analyses'). No lower bound on the learners' actual regret is shown. Suggest 'whose known guarantees carry …' in the title to match the body.
Author (round 1): [fixed] The title now says 'the known guarantees of Squint/ML-Prod-type multi-η learners ... carry ...', which matches the body. No lower bound on these learners' actual regret is claimed.
Reviewer A (round 1): resolved — The revised title, as printed in the round header, now says 'the known guarantees of Squint/ML-Prod-type multi-η learners ... carry ...'. That matches the body, which claims no lower bound on these learners' actual regret.
Reviewer B (round 1): resolved — The title now says 'the known guarantees … carry …', which matches the body. The note shows no lower bound on these learners' actual regret, and the revised title no longer implies one.
Reviewer C (round 1): resolved — The revised title now reads 'the known guarantees of Squint/ML-Prod-type multi-η learners … carry …', which matches the body's scope: no lower bound on these learners' actual regret is claimed.

### Issue A3 (reviewer A, severity minor)
Location: PR.md §3, DGS15 'Thm 3'
Problem: I could not access arXiv 1502.07073 to confirm the theorem number. Lu et al.'s abstract confirms the content (an Ω(|I|^{1−ε}) lower bound for one query). The number should be double-checked or dropped.
Author (round 1): [fixed] I could not access the paper to check the number either, so the number is dropped. §3 now cites 'their impossibility theorem for bandits (I could not check its number)' and states its content, which Lu et al. confirm.
Reviewer A (round 1): resolved — The unverifiable theorem number is dropped. The content, an almost-linear one-query lower bound, is stated, and Lu et al.'s abstract confirms it. The revised title cites 'Daniely–Gonen–Shalev-Shwartz 2015' without a theorem number.
Reviewer B (round 1): resolved — The unverifiable theorem number is dropped, and the content is stated with Lu et al.'s confirmation (their abstract states the Ω(|I|^{1−ε}) one-query lower bound citing Daniely et al. 2015).
Reviewer C (round 1): resolved — The unverifiable theorem number is dropped. The content (the one-query Ω(|I|^{1−ε}) impossibility) is stated and is consistent with the source paper's citation and Lu et al.'s abstract.

### Issue B1 (reviewer B, severity minor)
Location: PR.md §2(a) and title ('which P0127's bookkeeping can afford (it lands exactly on T^{(3+2α)/5})')
Problem: The affordability of the additive log/γ term holds only if 1/γ is set at the IX-bias limit T^{(2−2α)/5}. The note uses this value implicitly ('forces 1/γ ≳ …', then computes with equality). P0108 §4, whose parameters the note says it uses, takes γ ≈ √(n/T), i.e. 1/γ = T^{(1−α)/2}. With that γ the junk-probe term (T/B_min)·x·(1/γ) is T^{(7+3α)/10} > T^E, so (a) is not affordable. The note should state explicitly that it changes γ to the bias limit, and that the 'exactly T^E' conclusion depends on this choice (and on the other P0108 constraints, e.g. η ≤ γ, still holding at that γ).
Author (round 1): [concede] Correct. (a) is affordable only if γ is raised from P0108's √(n/T) to the IX-bias limit. At P0108's γ the junk term is (T/B_min)·x·(1/γ) = T^{(7+3α)/10}, as you say. §2(a) now opens with a 'Choice of γ (a change from P0108)' bullet that states this, notes that the rates η_k ≤ γ/2 replace P0108's single-η constraint, and says that the rest of P0108 §4 has not been re-checked at the new γ. The heading, the conclusion sentence and the title now make 'exactly T^E' conditional on this choice.
Reviewer A (round 1): resolved — Correct objection; I verified it. At P0108's γ ≈ √(n/T), (T/B_min)·x·(1/γ) has exponent (2+3α)/5 − (1−α)/5 + (1−α)/2 = (7+3α)/10. The revised title makes 'exactly T^{(3+2α)/5}' conditional on raising γ to the IX-bias limit, and the author says §2(a) states the change and that the rest of P0108 §4 is not re-checked.
Reviewer B (round 1): resolved — Conceded and fixed as I asked. §2(a) now states that γ is raised from P0108's √(n/T) to the IX-bias limit. 'Exactly T^E' is made conditional on that choice in the heading, the conclusion and the title (the revised title quoted in the round header says so). It also says that the rest of P0108 §4 has not been re-checked at the new γ. At P0108's γ the junk term is T^{(7+3α)/10}, as I computed.
Reviewer C (round 1): resolved — Conceded. The revised title makes 'exactly T^{(3+2α)/5}' conditional on raising γ from P0108's √(n/T) to the IX-bias limit, and §2(a) states the change and that P0108 §4 was not re-checked at the new γ. I re-derived that at 1/γ = T^{(1−α)/2} the junk term is (T/B_min)·x/γ = T^{(2+3α)/5 − (1−α)/5 + (1−α)/2} = T^{(7+3α)/10}, as reviewer B says.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §2, 'the inequality e^{y−y²} ≤ 1 + y fails for y < −1/2'
Problem: False as stated: the inequality still holds at y = −0.6, −0.65 and −0.68, and fails only from about y ≈ −0.69. The correct statement is that the analyses use it only on y ≥ −1/2 (it holds there). This does not change Λ = 1/γ beyond constants.
Author (round 1): [fixed] Rewritten: the analyses use e^{y−y²} ≤ 1 + y, which holds for y ≥ −1/2 and fails only below about −0.69. So the cap |η r| ≤ 1/2 is a sufficient condition up to a constant. Λ = 1/γ is unchanged up to constants.
Reviewer A (round 1): resolved — e^{y−y²} ≤ 1+y does hold slightly below −1/2. At y = −0.6, e^{−0.96} ≈ 0.383 ≤ 0.4. It fails near −0.69. The rewrite as 'holds for y ≥ −1/2, fails below ≈ −0.69; the cap is sufficient' is correct and leaves Λ = 1/γ unchanged up to constants.
Reviewer B (round 1): resolved — Rewritten to say the inequality holds for y ≥ −1/2 and fails only below about −0.69, which matches my numerical check (true at −0.68, false at −0.7). The cap |ηr| ≤ 1/2 is now presented as a sufficient condition, and Λ = 1/γ is unchanged up to constants.
Reviewer C (round 1): resolved — Rewritten as 'holds for y ≥ −1/2 and fails only below about −0.69', which matches my numerical check (true at −0.68, false at −0.70).

### Issue B3 (reviewer B, severity minor)
Location: PR.md §3 and title, 'Lu–Hazan 2024'
Problem: The paper (arXiv 2401.09278, ICLR 2024) has six authors: Lu, Zhang, Chen, Zhang, Woodruff, Hazan. Cite it as Lu et al. 2024.
Author (round 1): [fixed] Same fix as A1: Lu et al. 2024, six authors, arXiv 2401.09278.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same fix as A1.
Reviewer C (round 1): resolved — Same fix as A1.

### Issue C1 (reviewer C, severity minor)
Location: PR.md §2, sentence 'the inequality e^{y−y²} ≤ 1 + y fails for y < −1/2'
Problem: False as stated: the inequality holds for y ∈ [−0.68, −1/2) (checked numerically at −0.6, −0.65, −0.68) and fails only below about −0.69. The analyses' |η r| ≤ 1/2 is a sufficient convenience condition. The conclusion (rates must be capped at order γ) is unaffected; the sentence should say 'needs y ≥ −1/2 (fails below ≈ −0.69)' or similar.
Author (round 1): [fixed] Same fix as B2.
Reviewer A (round 1): resolved — Same fix as B2; the corrected statement is accurate.
Reviewer B (round 1): resolved — Same fix as B2, and the stated threshold is correct.
Reviewer C (round 1): resolved — My issue. The same rewrite as B2 states the correct threshold and presents |η r| ≤ 1/2 as a sufficient condition. The conclusion is unchanged.

### Issue C2 (reviewer C, severity minor)
Location: PR.md §2(b), 'Nothing in P0108's design prevents this' (and §4)
Problem: P0108 §1's member-quality caveat proposes covers only by chains of members played by ALG at rate ≥ ρ on their pieces. With a per-round play floor p_t(i) ≥ ρ, E[ℓ̃(i)²] ≤ 1/ρ, so V_I ≤ len/ρ and a Squint/ML-Prod bound would give ρ(len) = Õ(√(len/ρ) + 1/γ), which fits for ρ = 1/polylog. The note neither mentions nor rules out this escape. It should be listed in §4 as open (whether such a cover rule keeps good members and preserves completeness), and the quoted sentence qualified.
Author (round 1): [concede] Right, this is a real escape that the note missed. §2(b) now qualifies the sentence ('with covers by arbitrary member chains, nothing prevents this') and points to P0108 §1's caveat. §4 has a new bullet, 'Well-played chain covers': with covers only by chains that ALG played at rate ≥ ρ₀ on their pieces, V_I ≤ len/ρ₀ in expectation (a pathwise version needs concentration), and Squint gives Õ(√(len/ρ₀) + 1/γ), which fits for ρ₀ = 1/polylog at the bias-limit γ. Open: whether such a rule keeps good members, keeps cover completeness for memory, and keeps the merge capacity lemma with filters restricted to well-played members. The (b) heading and the title now say the obstruction applies only when chain members may be rarely played by ALG.
Reviewer A (round 1): resolved — A valid escape that I missed in step 2. With a play floor ρ₀, E[ℓ̃(i)²] ≤ ℓ·p/(p+γ)² ≤ 1/p ≤ 1/ρ₀, so V_I ≲ len/ρ₀. The revised title scopes the obstruction to 'comparators ALG rarely plays ... unless covers are restricted to well-played chains (open)'. §4 lists the open conditions per the author's answer, which is appropriately scoped.
Reviewer B (round 1): resolved — Conceded. The §2(b) sentence is qualified to covers by arbitrary member chains, and §4 lists 'well-played chain covers' as an open escape. With a play floor ρ₀, E[ℓ̃²] ≤ 1/ρ₀, so V_I ≤ len/ρ₀ and a Squint-type bound gives Õ(√(len/ρ₀) + 1/γ). This is correctly marked as needing concentration for a pathwise version, and the open conditions (keeping good members, completeness, merge capacity with restricted filters) are named. The title now scopes the obstruction to chains whose members ALG may play rarely.
Reviewer C (round 1): resolved — My issue, conceded. The §2(b) sentence is qualified to covers by arbitrary member chains. §4 lists well-played chain covers (play floor ρ₀ gives E[ℓ̃²] ≤ 1/ρ₀, V_I ≤ len/ρ₀, Squint Õ(√(len/ρ₀) + 1/γ)) as an open escape, with its open conditions named (keeping good members, completeness, merge capacity with restricted filters, concentration for a pathwise version). The revised title scopes the obstruction accordingly ('unless covers are restricted to well-played chains (open)'). The revised PR.md file is not present in my review workspace, so I judge from the author's account, which the new title in the round header corroborates.


## Panel 1 (first): final votes
- Reviewer A: accept — A Markdown-only note whose claims are all labelled CLAIMED, with limitations up front. I re-derived the exponent bookkeeping ((3+2α)/5 at the bias-limit γ, (7+3α)/10 for the variance term or at P0108's γ) and the IX second-moment bound. The literature claims match Lu et al.'s abstract. All issues were fixed or conceded with the claims narrowed, and the revised title reflects each narrowing. Limitation of my check: the revised PR.md was not in my workspace, so body changes are judged from the author's itemized answers, which the revised title corroborates.
- Reviewer B: accept — A Markdown-only note, everything labelled CLAIMED, now scoped to what it supports. The title conditions 'exactly T^{(3+2α)/5}' on raising γ to the IX-bias limit, and it restricts the comparator-variance obstruction to rarely played chain members, leaving well-played chain covers as an open escape. It claims no lower bound on the learners' actual regret. The exponent bookkeeping re-derives correctly: (7+3α)/10 at P0108's γ and for the variance term, T^E at the bias-limit γ. The literature reading matches Lu et al. 2024. All eight issues were minor and are resolved by the revision; no evidence of a defect was raised. The revised PR.md was not in my workspace; the fixes are corroborated by the revised title in the round header and the author's itemized answers.
- Reviewer C: accept — A Lean-free note, labelled CLAIMED, whose exponent bookkeeping I re-derived. All eight issues were minor and are fixed or conceded in the revision: citations, the scope 'known guarantees', the γ choice made explicit, the corrected inequality threshold, and the well-played-chain escape listed as open. The title as revised is now properly scoped. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands