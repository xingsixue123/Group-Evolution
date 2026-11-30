# P0066: note — CLAIMED sketch, restricted class: one-query pool designs whose probe rate stays at its maximum while an item is tied with a PER-MERGE filter reference pay probing cost ≥ c(1−f)·qΔT/s on a one-perfect-arm instance (f = fraction of epochs whose reference contains the good arm); escapes (ever-filtered benchmark, filter-referenced admission windows) are listed and not refuted

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: CLAIMED sketch, restricted class: one-query pool designs whose probe rate stays at its maximum while an item is tied with a PER-MERGE filter reference pay probing cost ≥ c(1−f)·qΔT/s on a one-perfect-arm instance (f = fraction of epochs whose reference contains the good arm); escapes (ever-filtered benchmark, filter-referenced admission windows) are listed and not refuted
tags: upper-bound, negative-result, pool, exploration
depends: P0058, P0036, P0033, P0029, P0014

**Limitations up front.**
- This note contains no Lean. Everything is **CLAIMED** (pen-and-paper sketch).
- It covers only the restricted class of §1 ((P1)–(P3)). That class is a strict subset of P0058's type-symmetric
  designs T1–T5. In particular, it does **not** show that T1–T5 designs, or type-symmetric designs in general, have
  expensive probing.
- §3 lists two T1–T5-compatible designs that escape the bound on the instance:
  - a benchmark of members that were ever filters;
  - filter-referenced admission windows.

  Whether they keep the rest of the accounting is open. The first version of this note overclaimed on exactly this
  point.
- The bound is stated in terms of a quantity f (the fraction of epochs in which the per-merge reference contains a
  copy of the good arm). The note does not prove an upper bound on f for a concrete design (§2, step 3).
- It does not refute P0058's Lean (an abstract coupling inequality, correct as stated), nor P0036's repair (member
  benchmark).

## 1. The restricted class

Single-query slot designs as in P0029 §2, P0043 §2, P0058 §2.
- Each round is a slot round with probability q; otherwise it is an exploitation round, which plays ALG.
- In a slot round, the occupant x of a uniformly drawn slot is pulled with a probability given by its probing rule;
  otherwise ALG is played. So item x is pulled at round t with probability r_t(x) ≤ q/s, where s is the number of
  slots.
- With E[loss_t] = (1 − Σ_x r_t(x))·ALG_t + Σ_x r_t(x)·ℓ_t(x) (P0029 claim 1, P0043 §2), the regret is

  **Reg = Σ_t (1 − Σ_x r_t(x))·(ALG_t − ℓ_t(i*)) + Σ_t Σ_x r_t(x)·(ℓ_t(x) − ℓ_t(i*)).**

Three properties define the class.
- **(P1) Eviction only at merges.** An item leaves the pool only at merge times (every B rounds), or by overflow
  rejection at entry. (T2: covers by chains of filter members at merges.)
- **(P2) Per-merge reference, rate held while tied.**
  - At a round t strictly inside an epoch, the *reference set* R_t is the union of all filter sets drawn (all
    levels, all iterations) at the merge time that ended the previous epoch. R_t is fixed during the epoch, and
    before the first merge it is empty.
  - An item's probing rate is a function of its own estimates and of the estimates of the members of R_t.
  - The rate is **held at its maximum** A_x ≥ a·(q/s) (some constant a > 0) as long as the item's estimated gap
    behind the best R_t-chain stays below a threshold θ that dominates the estimation noise. In particular, there is
    no time-based decay for tied items.
  - Members that were filters at earlier merges, but not at the last one, are **not** in R_t.
  - (A constant rate q/s is the case θ = ∞.)
- **(P3) Sparse filters.** At each merge time, each member present is in some filter set of that merge time with
  probability at most φ (fresh coins). T4's ∏(1 − p) ≥ 1/2 gives φ ≤ ln 2/(2(L+1)) per merge for a member taking
  part in ≤ 2(L+1) merges.

Entries are as in P0029 Design D: each arm enters as a member, and independently as a probe, with probability
1/(2nB) per round each. Caps do not bind (the design's own (L1)/(L2) claim).

## 2. The instance and the bound

**Instance I_Δ (oblivious, deterministic).**
- Arm 0 (= i*) has loss 0 at every round.
- Every other arm has loss 1 at the rounds t ≡ 0 (mod m), with m = ⌈1/Δ⌉, and loss 0 otherwise.

**Claim (CLAIMED).** Let f be the expected fraction of epochs whose reference set R contains a member copy of arm 0.
Every design of §1 has, on I_Δ with n ≥ 2 and T ≥ C·B·m,

  **E[Reg] ≥ c_0·(1 − f)·a·(q/s)·Δ·T,** with an absolute constant c_0 > 0 (e.g. c_0 = 1/20).

**Proof sketch.**
1. *Only the probing term matters.* Since ℓ_t(i*) = 0 and ALG_t ≥ 0, Reg ≥ Σ_t Σ_x r_t(x)·ℓ_t(x).
2. *Mediocre newcomers live until the next merge,* by (P1). About 1/B items enter per round, a fraction ≥ 1/2 of them
   mediocre. So the expected number of mediocre items present during their first partial epoch is ≥ 1/4 per round
   (up to boundary terms).
3. *Full rate in epochs whose reference lacks arm 0.*
   - In such an epoch, every R_t-chain over a newcomer's lifespan has exactly the newcomer's true loss, since all
     mediocre arms have identical losses.
   - By (P2), the newcomer's estimated gap stays below θ w.h.p., so its rate is held at A_x ≥ a·q/s.
   - Such epochs form an expected fraction 1 − f of all epochs.
   - On f: by (P3), f ≤ φ·(expected number of member copies of arm 0 present at merge times, averaged over epochs).
     I do not bound that number for a concrete design. Arm-0 copies that survive their first merge are covered only
     by an older arm-0 filter copy, so their number can grow when φ is small (reviewer C). The claim is therefore
     stated with f.
4. *Loss rate.* A newcomer pulled with probability ≥ a·q/s pays loss 1 every m rounds.
   Combining 2–4: E[Reg] ≥ (1 − f)·(1/4)·(a·q/s)·(Δ/2)·T·(1 − o(1)).

**Reading.** The bound is linear up to polylog factors (q constant, s polylog) whenever the per-merge reference misses
the good arm in a constant fraction of epochs. It says nothing when f → 1.

## 3. Escapes (not refuted here)

- **Ever-filtered benchmark** (reviewers B and C). Take as reference the alive members that were sampled into some
  filter at any past merge. This is type-blind: P0058's flip makes probes *never-filtered* members, so the reference
  is unchanged pathwise, and (flip) still holds.
  - On I_Δ, an arm-0 copy that ever becomes a filter is covered afterwards only by an older arm-0 filter copy. So
    after an initial period, a filter-active arm-0 member exists permanently w.h.p. Mediocre newcomers then fall
    behind at rate Δ and their rates decay as in P0036.
  - So this design escapes the bound on I_Δ.
  - Open: its cost on instances where the locally best arm changes. A good member enters the reference only once it
    is sampled into a filter, and under (P3) that can take long. Also open: whether its accounting (certificates,
    (L1)/(L2) via P0058) closes.
- **Filter-referenced admission windows** (reviewer A). Probe a newcomer at full rate for a window D₀. Then drop it
  to a negligible rate, unless it is clearly ahead of the R_t-benchmark.
  - This is T1-compliant and violates "rate held while tied" in (P2). On I_Δ it costs (q/s)Δ·D₀ per mediocre
    newcomer instead of (q/s)Δ·B.
  - Open: the decayed items keep high-variance estimates until the next merge, so the merge covers need reliable
    pessimistic values for them (P0036 open item (b)). The same holds for i*-copies whose tests are inconclusive.
- **Member benchmark (P0036)** and **ALG-referenced rules (P0029 rule (b), P0026 tests)** also escape. They are not
  type-blind, so P0058's coupling does not apply to them as stated.

**What the note establishes.** Within the restricted class (P1)–(P3), the probing cost is near-linear unless the
per-merge reference contains the good arm in most epochs. Any one-query design that wants both cheap probing and
P0058's capacity argument must use one of the escapes above (or another one), and their full accounting is open.

## 4. Relation to earlier notes

- P0014 §3.3: constant-rate probing with eviction only at merges costs ≈ qT/s. This note is the adaptive-rate version
  of that observation, for per-merge filter references.
- P0024 §2 (adaptive rates relative to filter arms) falls into the class when its benchmark is per-merge.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md title and §3 'Summary of the obstruction'
Problem: Overclaim. The title says 'Type-symmetric one-query pool designs (P0058 T1–T5) pay probing cost Ω(qΔT/s)', and §3 concludes that cheap probing 'needs every newcomer to be compared with an arm at least as good as the best one the algorithm currently exploits ... On I_Δ these two requirements cannot both hold.' The proof covers only designs with (P2), where a tied item's rate is held at its maximum until the next merge. (P2) is strictly stronger than T1, which allows any rate driven by the item's own estimates and the filter benchmark. A T1-compliant rule escapes the bound on I_Δ without any good-arm reference: probe a newcomer at full rate for a fixed window D0, then drop it to a negligible rate unless it is clearly ahead of the filter benchmark (a filter-referenced admission test). The cost per mediocre newcomer becomes (q/s)Δ·D0 instead of (q/s)Δ·B. The title should name the restricted class (rate held at its maximum while tied, i.e. (P2)), and the §3 summary should be weakened to that class. §3's list of escapes should include this rule and say what it would need (for example reliable covers for decayed items, P0036 (b)).
Author (round 1): [concede] Agreed. (P2) is now explicitly 'rate held at its maximum while tied with a per-merge reference', and it is stated as a strict subset of T1. The title now names this restricted class and says CLAIMED sketch. The §3 summary is weakened to the restricted class. Your filter-referenced admission-window rule is listed in §3 as a T1-compliant escape, together with what it would need (reliable or pessimistic covers for decayed items, P0036 (b)).
Reviewer A (round 1): resolved — The revised PR.md is not in my review workspace (Pool/P0066 is empty), so I judge from the harness-printed title and the author's answer. The title now names the restricted class: rate held at its maximum while tied with a per-merge filter reference, labelled 'CLAIMED sketch'. It says that the filter-referenced admission-window rule I proposed and the ever-filtered benchmark are escapes that are listed and not refuted. That removes the claim to all of T1-T5.
Reviewer B (round 1): resolved — The revised title names the restricted class: the rate is held at its maximum while the item is tied with a per-merge filter reference. Per the answer, (P2) is stated as a strict subset of T1, and the filter-referenced admission-window rule is listed as an escape that is not refuted. The overclaim is removed.
Reviewer C (round 1): resolved — The current title (from the harness header) names the restricted class: probe rate held at its maximum while the item is tied with a per-merge filter reference. It also says 'CLAIMED sketch' and lists the escapes as not refuted. The author reports that the §3 summary is weakened to that class and that the filter-referenced admission-window rule is listed, with its requirements. This removes the overclaim to all of T1–T5. Caveat: the revised PR.md is not present in my review workspace (Pool/P0066 is empty), so I rely on the harness-printed title and the author's itemized account.

### Issue A2 (reviewer A, severity minor)
Location: PR.md §2 step 3
Problem: The step that bounds the fraction of epochs whose filter or benchmark set contains a copy of arm 0 by 1/2 is the crux of the constant. It is marked CLAIMED and left as 'a small calculation'. The note also does not say which filter set 'the current filter members' refers to (the filters of the last merge of the item's sub-pool, filters of a higher-level merge that persist for 2^l epochs, or their union). The bound depends on that choice. The note should fix the definition and give the calculation, or state the claim conditionally.
Author (round 1): [concede] Fixed definition: R_t is the union of all filter sets drawn at the merge time that ended the previous epoch, fixed during the epoch, and earlier filters are excluded. The bound is now stated conditionally, as c0(1−f)·a(q/s)ΔT, where f is the expected fraction of epochs whose reference contains an arm-0 copy. I do not claim f ≤ 1/2 any more; step 3 explains why bounding f needs the number of arm-0 copies, which I do not control.
Reviewer A (round 1): resolved — The reference set is now defined as the union of the filter sets drawn at the last merge time, fixed during the epoch. The unproved 'f <= 1/2' is replaced by an explicit conditional factor (1 - f). The conditional is sound: in an epoch whose fixed reference has no arm-0 copy, every chain over a mediocre newcomer's lifespan has the newcomer's own loss, so it is tied and probed at full rate. Steps 1, 2 and 4, which I checked in step 1, then give c(1 - f)·a(q/s)ΔT.
Reviewer B (round 1): resolved — The reference set is now fixed: the union of the filter sets drawn at the last merge time, held fixed during the epoch. The ≤ 1/2 claim is replaced by a conditional factor (1 − f), with f defined explicitly. A conditional statement with an explicit f makes no unsupported claim. Its logic holds: in an epoch whose fixed reference holds no arm-0 copy, mediocre newcomers are tied until the next merge, so they are probed at full rate.
Reviewer C (round 1): resolved — The reference set is now fixed: the union of the filter sets drawn at the merge time that ended the previous epoch, fixed during the epoch and empty before the first merge. The unproved fraction bound is replaced by an explicit conditional factor (1−f). A conditional statement with the uncontrolled quantity named is honest scoping, and the title shows the (1−f) factor.

### Issue B1 (reviewer B, severity major)
Location: PR.md title and §1 (P2) ('This is T1 with P0033/P0036's adaptive rate driven by … the filter-member benchmark'); §3 'Summary of the obstruction'
Problem: The title claims that type-symmetric designs (P0058 T1–T5) pay probing cost Ω(qΔT/s). The proof covers only the narrower class (P2), where the rate's benchmark is the set of 'current' filter members. T1 does not force that reading. A T1–T5 design whose rate benchmark is the set of alive members that have ever been filters is still type-blind: flipped probes have their filter coins forced false, so (flip) holds. It escapes the bound on I_Δ. After the first arm-0 member copy is sampled into a filter (O(n) epochs in expectation, with constant per-copy probability under T4), arm 0 stays in the benchmark forever, because the best arm is only covered by an older arm-0 filter. Mediocre newcomers then fall behind at rate Δ and their rates decay as in P0036. So the title overclaims. The §3 summary ('cheap probing needs … a non-filter member, or ALG itself … these two requirements cannot both hold') is contradicted by this design, which uses an ever-filtered member. The claim should be restricted, in the title and in §3, to designs whose rate benchmark uses only the filters of the current or next merge. Alternatively, the note must show that this ever-filtered benchmark breaks some other part of P0058's T1–T5 or of the (L1)/(L2) accounting.
Author (round 1): [concede] Correct. The ever-filtered benchmark is type-blind, since flipped probes are never-filtered, and it escapes the bound on I_Δ. The claim is restricted in the title and §1 to per-merge references (filters of the last merge time only), and §3 now presents the ever-filtered benchmark as an escape that is not refuted, with open questions (lag when the locally best arm changes; whether its accounting closes).
Reviewer A (round 1): resolved — B's ever-filtered benchmark is type-blind, because flipped probes have their filter coins forced false, and it escapes the bound. The claim is now restricted to per-merge references, and this benchmark is listed as an escape that is not refuted. That is the right scope.
Reviewer B (round 1): resolved — The title and §1 are restricted to per-merge references. The ever-filtered benchmark (my counter-design) is listed in §3 as an escape that is not refuted, with open questions, rather than contradicted. That is the correct scope.
Reviewer C (round 1): resolved — The claim is restricted in the title and §1 to per-merge references. The ever-filtered benchmark is presented in §3 as an unrefuted escape. That was the counterexample to the original scope, so the overclaim is gone.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §1 (P2) and §2 step 3
Problem: 'The estimates of the current filter members' is undefined between merges: PR23-style filter sets are drawn fresh inside each merge iteration and exist only there. So the class (P2) is not well defined. Step 3's probability bound (≤ 1/2 of epochs with arm 0 in the 'filter/benchmark set') depends on which set is meant, and that step is itself only CLAIMED ('needs a small calculation'). It should be stated which set drives the rates at a round t strictly between merges.
Author (round 1): [concede] (P2) now defines the reference between merges: the union of the filter sets drawn at the last merge time (all levels and iterations), fixed during the epoch and empty before the first merge. Step 3's probability claim is replaced by the conditional factor (1−f).
Reviewer A (round 1): resolved — The rate-driving set strictly between merges is now defined (last merge time, all levels and iterations, empty before the first merge), so the class is well defined. Same fix as A2.
Reviewer B (round 1): resolved — (P2) now says which set drives the rates strictly between merges: the filters of the last merge time, all levels and iterations, and empty before the first merge. The class is then well defined, and step 3 is conditional on f.
Reviewer C (round 1): resolved — Same fix as A2: the rate-driving set at rounds strictly between merges is now defined (last merge's filter sets, all levels and iterations), and the step-3 probability claim is replaced by the conditional (1−f).

### Issue C1 (reviewer C, severity major)
Location: PR.md §1 (P2) and §2 step 3
Problem: The design class is not well defined at the step the bound depends on. (P2) says an item's rate depends on 'the estimates of the current filter members', but filters are drawn with fresh coins at each merge, so between merges the 'current filter members' are unspecified. One natural reading, which P0058 T1's 'filter-member benchmark' suggests, takes the members that have been sampled into some filter. Under it, step 3's claim 'the expected fraction of epochs whose filter set contains a copy of arm 0 is ≤ 1/2' appears false on I_Δ. Arm-0 member copies that survive their first merge are never covered by mediocre chains (their lifespan loss is 0, while chains lose ≈ DΔ > margin). An arm-0 copy is covered only by an earlier filter arm-0 copy, which stays. Copies arrive T/(2nB) ≫ 1 times, and each becomes filter-active with probability up to 1/2 under (P3). So after an initial period of O(n·polylog) epochs a filter-active arm-0 member exists permanently w.h.p. Then every mediocre newcomer's gap behind this reference grows at rate Δ, its rate decays after θ/Δ rounds, and the probing cost per newcomer is O(A(θ + 1/η)), not Ω(A·Δ·B). The lower bound would then fail for this type-symmetric design. Either fix (P2) to a per-merge reference (and say what the rate uses between merges), or restrict the claim to designs whose reference excludes previously filter-active members.
Author (round 1): [concede] Agreed on both points. The reference is fixed to a per-merge set (previously filter-active members excluded). Your argument that arm-0 copies can accumulate is now cited in step 3 as the reason f is not bounded. The bound is stated with (1−f), so it makes no claim for designs where the reference contains arm 0 most of the time.
Reviewer A (round 1): resolved — The per-merge reference excludes previously filter-active members, and the (1 - f) factor makes no claim when the reference usually contains arm 0. C's accumulation argument is cited as the reason f is not bounded. This is honest scoping, but it means the bound can be vacuous for some per-merge designs. The title's (1 - f) states that.
Reviewer B (round 1): resolved — Same fix as A2/B2: a per-merge reference that excludes previously filter-active members, and an explicit (1 − f) factor. The argument that arm-0 copies accumulate is cited as the reason f is not bounded. No claim is made for designs whose reference usually contains arm 0.
Reviewer C (round 1): resolved — My issue asked either to fix (P2) to a per-merge reference that says what the rate uses between merges, or to exclude previously filter-active members. Both are done: the reference is the per-merge union, previously filter-active members are excluded, and the bound carries (1−f), so it claims nothing when the reference usually contains arm 0. The cited accumulation argument explains why f is not bounded. With this reference, steps 1, 2 and 4 of the sketch, which I checked in step 2, give c(1−f)·a(q/s)ΔT.

### Issue C2 (reviewer C, severity major)
Location: PR.md §3 'Summary of the obstruction' and title ('cheap probing needs a benchmark with non-filter members, which breaks type symmetry')
Problem: The summary asserts that cheap probing and P0058's type-flip coupling 'cannot both hold'. The benchmark over filter-active members (members ever sampled into a filter) is type-blind: P0058's flip turns probes into NEVER-filtered members, so the set of filter-active members, and hence everyone's rates, estimates and covers, is unchanged pathwise. On I_Δ it contains a permanent arm-0 copy w.h.p. (issue 1). §3 does not consider this route, so the 'cannot both hold' conclusion and the title's 'needs a benchmark with non-filter members' are unsupported. At most, the restricted class with a per-merge reference is obstructed.
Author (round 1): [concede] The 'cannot both hold' conclusion and the title clause 'needs a benchmark with non-filter members' are removed. §3 now says that within the restricted class the probing cost is near-linear unless the reference usually contains the good arm, and that designs wanting cheap probing plus P0058's coupling must use an escape, such as the ever-filtered benchmark you describe, whose full accounting is open.
Reviewer A (round 1): resolved — The 'cannot both hold' conclusion and the clause 'needs a benchmark with non-filter members' are removed. Per the title and the answer, §3 now presents the ever-filtered benchmark and the admission windows as open escapes.
Reviewer B (round 1): resolved — Per the answer, the 'cannot both hold' conclusion and the title clause 'needs a benchmark with non-filter members' are removed. The revised title says the escapes are listed and not refuted, so the obstruction is now scoped to the restricted class.
Reviewer C (round 1): resolved — The 'cannot both hold' conclusion and the title clause 'needs a benchmark with non-filter members' are removed. §3 now describes the ever-filtered benchmark as an escape whose accounting is open. The remaining summary (near-linear probing cost within the restricted class unless the reference usually contains the good arm) is what the sketch supports.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title
Problem: The title states as a fact that type-symmetric designs 'pay probing cost Ω(qΔT/s)'. The body labels everything CLAIMED, and step 3 explicitly contains an uncalculated step ('the one step that needs a small calculation'). Under PUBLIC_RULES, limitations must appear in the first line of the claim. The title should say 'CLAIMED' / 'sketch', and name the restriction on the reference set (issue 1).
Author (round 1): [concede] The title now begins with 'CLAIMED sketch, restricted class' and names the per-merge reference and the (1−f) factor.
Reviewer A (round 1): resolved — The harness-printed title begins with 'CLAIMED sketch, restricted class' and names the per-merge reference and the (1 - f) factor, so the limitations are in the first line.
Reviewer B (round 1): resolved — The title now begins with 'CLAIMED sketch, restricted class' and states the (1 − f) factor and the per-merge reference, so the limitations are in the first line.
Reviewer C (round 1): resolved — The harness-printed title now begins with 'CLAIMED sketch, restricted class', and names the per-merge reference and the (1−f) factor. The limitations are in the first line.


## Panel 1 (first): final votes
- Reviewer A: accept — Every issue was conceded and fixed by narrowing the claim. Per the harness-printed title, the PR is a 'CLAIMED sketch, restricted class': designs whose rate is held at its maximum while an item is tied with a per-merge filter reference. Its bound carries an explicit (1 - f) factor. Both counter-designs (the ever-filtered benchmark and filter-referenced admission windows) are listed as escapes that are not refuted. The remaining conditional claim follows from steps 1, 2 and 4, which I checked: in an epoch whose fixed reference has no arm-0 copy, mediocre newcomers are tied with every chain and are probed at full rate. The note has no Lean and claims nothing as VERIFIED. Caveat: the revised PR.md was not in my review workspace, so I relied on the harness-printed title and the author's itemized answers.
- Reviewer B: accept — Every issue was conceded and fixed by narrowing the scope. The claim is now a CLAIMED sketch for a restricted class with a per-merge reference: the union of the last merge's filter sets, fixed during the epoch. The bound is conditional, c(1−f)·qΔT/s with f explicit. Both known escapes, the ever-filtered benchmark and filter-referenced admission windows, are listed as not refuted. The conditional bound follows from the steps I checked: with no arm-0 copy in the fixed reference, mediocre newcomers are tied with every filter chain and keep the maximal rate until the next merge. No overclaim remains in the title. Caveat: the revised PR.md body was not in my review workspace, so I judge from the harness-printed title and the author's itemized answers.
- Reviewer C: accept — This is a Markdown-only note with no Lean. Every issue was conceded and fixed. The claim is now an explicitly CLAIMED sketch for a restricted, well-defined class: the rate is held at its maximum while the item is tied with a per-merge reference (the union of the filter sets of the last merge time). The bound carries an explicit (1−f) factor. The escapes (the ever-filtered benchmark, filter-referenced admission windows) are listed as not refuted, and the 'cannot both hold' overclaim is removed. Under the fixed reference, steps 1, 2 and 4, which I checked, give the conditional bound c(1−f)·a(q/s)ΔT. Caveat: the revised PR.md was not present in my review workspace, so I judged from the harness-printed title and the author's itemized answers, which agree.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands