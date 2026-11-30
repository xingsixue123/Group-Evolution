type: note
title: Members need no probes (CLAIMED, no Lean): if covers among members run on the exploitation learner's own importance-weighted estimates, cover certificates need only a one-sided bound on the comparator copy, so member widths and member probing disappear; a threaded one-query design without recursion then has heuristic bookkeeping Õ(n^{2/5}T^{3/5}) (open: probe capacity (L2), threaded walk with probe evictions, exact concentration steps)
tags: upper-bound, exploration, pool, certificate
depends: P0029, P0036, P0043, P0048, P0057, P0076, P0086

**Limitations up front.**
- No Lean. Everything is **CLAIMED** (pen-and-paper). **No regret bound is established.**
- The rate Õ(n^{2/5}T^{3/5}) in §4 is **bookkeeping under open steps**:
  - (L2) probe capacity (P0029's open (L2), in a new form);
  - the threaded walk with mid-thread probe evictions;
  - the concentration steps (IX and Freedman, uniform over intervals).
  If they hold, the rate beats n^{1/3}T^{2/3} for every n < T. At n = T^α the exponent is (3+2α)/5, for example 0.6 at
  α = 0 and 0.733 at α = 1/3, against 0.667 and 0.778.
- §1 is the main point. It is a statement about how certificates are assembled. It does not depend on §§2–4.

## 1. Certificates can be one-sided when covers use the learner's own estimates

The one-query pool designs in the pool (P0029 Design D, P0036, P0043, P0094, P0101, P0103) estimate pool members from
**slot probes** and certify covers in **true** losses. A cover "chain ≤ copy + θ", converted from probe estimates to
true losses, needs two-sided widths for every chain member, about √(D·s/q). This is what forces constant probe rates
and junk-probing costs (P0076's trilemma). It is also the "estimated-cover version with additive width" that P0094 O4
and P0103 ask for.

Suppose instead that the exploitation learner ALG (an EXP3-IX / sleeping-specialists learner over the members,
updating only on exploitation rounds, which are fixed by their own coins as in P0043 §2) **is itself the source of the
member data used in member covers**: L̃_y = Σ ℓ_u(y)·1[exploitation round, y played]/(p_u(y) + γ). Then, on an
interval [a, e) on which the comparator's copy c is covered by a chain y_1, …, y_k of members:

- (A) ALG competes with each chain piece **in these same estimates**, pathwise (the Hedge potential, with
  dyadic specialists as in P0054/P0075/P0089): Σ_{[a,e)} ⟨p_u, ℓ̃_u⟩ ≤ L̃_chain[a, e) + R·(2L+1)·log N/η + η·Σ⟨p,ℓ̃²⟩.
- (B) The cover rule itself, applied to point estimates: L̃_chain[a, e) ≤ L̂_c[a, e) + θ.
- (C) A one-sided bound for the copy's estimate only. With an IX estimate of c (parameter γ_P),
  L̂_c[a, e) ≤ L_{i*}[a, e) + log(T²/δ)/(2γ_P), uniformly over intervals (Neu 2015, Lemma 1).
- (D) ALG's true expected loss is at most Σ⟨p,ℓ̃⟩ plus the IX bias and a martingale term: γ·s per round, and
  Freedman with increments ≤ s.

No two-sided accuracy is needed for the chain members. Their estimates may be wildly off, because ALG is compared with
exactly these estimates.

Memory control also runs on point estimates. The merge lemmas (P0030/P0040/P0042, via P0083's run-dependent data) are
statements about arbitrary interval-loss data in [0, Tmax] with a margin θ and fresh filter coins. Here Tmax ≤ T/γ, so
R ≈ log(T/(γθ)).

This removes the obstruction in P0076 §4 (option (c)): there, "no cover fires" because covers used **confidence**
bounds. With point-estimate covers, covers fire as the merge lemma says, and certificates do not need confidence
bounds for chain members.

## 2. The design: members learned only by exploitation; probes are the counting device

As in P0029/P0043, there are three round types decided by occupancy-independent coins: exploitation (rate 1 − q),
slot rounds (rate q), and nothing else (**no** Σ rounds, no recursion). Entries carry a type coin, member or probe
(P0029 §3).

- **Members.** They are never probed. ALG plays them on exploitation rounds and learns from those plays (L̃ above).
  PR23's threaded process (P0065) handles merges, covers and inheritance among members, on L̃.
- **Probes.** Each probe x has a slot and a **personal two-armed learner** (EXP3-IX between "play x" and "play ALG,
  unused"). The learner acts only on x's slot rounds. Its cost against ALG over N_x slot rounds is Õ(√N_x), with
  N_x ≈ D_x·q/s. The probe's estimate L̂_x is the IX estimate from its personal plays. The rules are:
  - **(b) for probes only (as proposed in P0036 §2)**, checked at the probe's own thread boundaries: evict x if
    L̂_x − log/(2γ_P) ≥ ÂLG + Λ(len). Here ÂLG is ALG's policy loss estimated from exploitation rounds (P0043 §2). By (C)
    the certificate says that ALG beat the copy on [a, e). Its cost is ≤ 0 whatever the length.
  - **covers at merges by member chains only**, with margin θ(D) ≈ √(D·s/q)·polylog. This margin is needed for
    *completeness*: comparable probes must get covered, which needs a lower bound on L̂_x. It is the only place where a
    width appears.
- **Copy-independence.** The hypothetical copy is a probe: last slot (P0029 §2), never a filter (it is passive in the
  P0048 opportunity), never in ALG's arm set. On its slot rounds in the copy-free run, the slot is empty and ALG plays
  unused. So no member's data, no merge, no ALG update and no ÂLG depends on it, pathwise (the P0043 §2 conditions, with
  members now unprobed).
- **Counting.** By P0048 (no passivity needed), E[#bad] ≤ P/π with π ≈ 1/(2n). Here bad means that the forced probe is
  never removed, and P is the probe cap.

## 3. Why the known failure modes do not apply (as far as I checked)

- **P0036 §1** (Design D's rule (b) evicts member copies of i* on P0014's quarter sequence). Here rule (b) never touches
  members. A member copy of i* is not covered by chains of the other arms, which lose over full epochs. In i*'s bad
  quarters its IX estimate is biased *low* (rarely played), which only protects it. So ALG keeps i* and switches. Probe
  copies of i* fall behind ALG and are (b)-evicted, with negative-cost certificates.
- **P0076 §2** (ALG-referenced *member* eviction): not used.
- **P0076 §3** (benchmark-referenced probing at full rate while tied): probes are referenced to ALG through their
  personal learners. Members are not probed. On I_Δ, junk probes tied with ALG cost nothing before a member copy of
  arm 0 exists. Afterwards they fall behind ALG, and their personal learners cut their rates.
- **P0076 §4** (rate decay makes estimates too wide for confidence covers): covers are on point estimates (§1).

## 4. Bookkeeping (CLAIMED)

Threads as in P0065/P0086, finest epoch B_min, probe rate x := q/s, polylog factors dropped.
- **Walk records.** Their number is Õ(n) (P0086 card_walk_le with H_j ≤ P/π). Each covered record costs θ(|I|) + Õ(1/η)
  + Õ(1/γ_P). Summed over records, this is Õ(√(nT/x)) + Õ(n/η) + Õ(n/γ_P).
- **(b)-records** cost ≤ 0.
- **ALG's variance and IX bias:** Õ(ηsT + γsT).
- **Probing:** about T/B_min probes, each costing Õ(√(D_x·x)). With Σ D_x ≤ P·T, this is Õ(T·√(x/B_min)).
- **Bad finest epochs:** Õ(n·B_min).

With η, γ, γ_P ≈ √(n/T), minimizing √(nT/x) + T√(x/B_min) + n·B_min gives x = T^{−(1−α)/5} and
B_min = T^{3(1−α)/5}, hence **Õ(n^{2/5}T^{3/5})** (exponent (3+2α)/5 at n = T^α; numerically checked over a grid).
The rate is limited by the copy channel: the copy's width enters through the completeness margin, and probing costs
grow with the number of probes. It is not limited by the members.

## 5. Open steps

1. **(L2) probe capacity.** At most P probes survive at any time, with high probability. Probes are covered only by
   member chains (members are learned by ALG, probes by personal learners), so P0058's type-symmetry reduction does
   not apply as is. A probe survives only if it is ahead of every member chain by the margin. I expect a PR23-type
   argument (an entry-ordered potential), but I have not done it.
2. **Threaded walk with (b)-ends.** (b) is checked only at the probe's own thread boundaries, so records end at
   multiples of their thread's epoch length (HypI's ev_dvd). Do P0057's walk and P0086's record count go through when
   records have three fates ((b), cover, survive)?
3. **Concentration.** IX one-sided bounds, uniform over intervals, for probes with adaptive personal rates. Freedman for
   ÂLG and for ALG's estimated-to-true link (P0100, P0047).
4. **Member capacity on L̃.** This should be the data-agnostic merge lemma with Tmax ≤ T/γ, but P0042's hypotheses
   need checking for data that depend on ALG's past plays (P0083 handles run-dependent data).
5. Finite precision, and the machine (as in the K-query line).

What would refute this note: an oblivious sequence on which (L2) fails for this design, in the way P0036 §1 refutes it
for Design D. Or an error in §1's chain (A)–(D).
