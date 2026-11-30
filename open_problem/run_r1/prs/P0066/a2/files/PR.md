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
