import Pool.P0239.ProbeCap
import Pool.P0171.VarT
import Pool.P0233.Path

/-!
# The credit term of P0194's probing bound, split by destination thread

P0223's `credit_D` bounds every rate jump into thread `j` by `x_j·(lead over BASE)` and pays, per jump window, ALG's
interval constant `ρ₀` (P0154/P0162's piece cutting) and ALG's slack `r` against the copy. With ROUND units (P0194),
threads exist down to epoch `1` (P0065's `BtHyp`), and a thread `j` with epoch `Bt j` has about `S'·T/Bt j` jumps into
it; at the rate floor `x_j ≈ √(n/T)` and `ρ₀ ≈ √(T/n)` (P0233's `ρOK`) this upper bound charges about `S'²·T/Bt j`,
linear in `T` for the fine threads (CLAIMED arithmetic on the upper bound; nothing here proves a lower bound). For those threads a jump's lead is trivially at most its window length (each round's gap is at
most `1`), and the window of a jump into a fine thread is short. `credit_D_split` uses the trivial bound on any chosen
set of `fine` threads and P0162's credit lemma on the others.
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0176 Pool.P0065 Pool.P0210

namespace Pool.P0256

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool)
  (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)

/-- A copy's lead over BASE on `[E x, t)` is at most the window length (BASE's policy loss is at most `1`, the copy's
loss at least `0`). -/
theorem lead_le_len (ω : ℕ → RC P) (x : ι) (t : ℕ) :
    Pool.P0223.lead P ℓ ω x t ≤ ((t - P.E x : ℕ) : ℝ) := by
  unfold Pool.P0223.lead Pool.P0154.isum
  rw [← Finset.sum_neg_distrib]
  calc ∑ u ∈ Ico (P.E x) t, -(ℓr P ℓ u x - bPol P ℓ ω u) ≤ ∑ _u ∈ Ico (P.E x) t, (1 : ℝ) :=
        Finset.sum_le_sum fun u _ => by
          have h1 := (Pool.P0216.bPol_mem P ℓ ω u).2
          have h2 : (0 : ℝ) ≤ ℓr P ℓ u x := by unfold ℓr; positivity
          linarith
    _ = ((t - P.E x : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

open Classical in
/-- **Split credit.** For any set `fine` of threads: the credit sum of P0223's `probe_pathD` is at most P0162's
bound restricted to the threads NOT in `fine` (coefficient `S'·Σ_{j ∉ fine} x_j` on `(BASE − ALG)[0,T)`, per-thread
slack) plus `Σ_{j ∈ fine} x_j·Σ_{(x,t) ∈ Wj} (t − E x)` (trivial bound on the jump windows into fine threads). -/
theorem credit_D_split (ω : ℕ → RC P) (T : ℕ) (hT : 1 ≤ T) (hlay : Pool.P0191.LayOK P.sl P.lay)
    (hfit : ∀ t < T, Fits P.Lv P.sl (sp P ℓ ω ωs φ t))
    (hxr : ∀ j, 0 < P.xr j) (hanti : ∀ i j : Fin P.D, i ≤ j → P.xr j ≤ P.xr i)
    (fine : Fin P.D → Prop) [DecidablePred fine]
    (v : ℕ → ℝ) (ρ₀ c : ℝ) (hv : ∀ u, 0 ≤ v u) (hρ₀ : 0 ≤ ρ₀) (hc : 0 ≤ c)
    (hint : ∀ a b, a ≤ b → b ≤ T →
      -Pool.P0154.isum (fun u => bPol P ℓ ω u - aPol P ℓ ωs φ ω u) a b ≤
        ρ₀ + Pool.P0154.isum v a b + c * Real.sqrt ((b : ℝ) - a))
    (r : ι → ℕ → ℝ)
    (hA : ∀ x t, t ≤ T → P.E x < t → (∀ u, P.E x ≤ u → u < t → x ∈ active P ℓ ω ωs φ u) →
      Pool.P0154.isum (fun u => aPol P ℓ ωs φ ω u) (P.E x) t ≤
        Pool.P0154.isum (fun u => ℓr P ℓ u x) (P.E x) t + r x t) :
    ∑ x ∈ univ.filter (fun x => P.E x < T),
        ∑ t ∈ Ico (P.E x + 1) (Pool.P0223.bOf P ℓ ωs φ hD hLv hlev ω T x),
          (Pool.P0209.rateD P ℓ ωs φ ω t x - Pool.P0209.rateD P ℓ ωs φ ω (t - 1) x) *
            max 0 (-Pool.P0154.isum (fun t => ℓr P ℓ t x - bPol P ℓ ω t) (P.E x) t)
      ≤ ((∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j) *
          Pool.P0154.isum (fun u => bPol P ℓ ω u - aPol P ℓ ωs φ ω u) 0 T
        + ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j * ((∑ j : Fin P.D, (P.sl j : ℝ)) * ρ₀ *
            (2 * (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card + 1)
          + (∑ j : Fin P.D, (P.sl j : ℝ)) * Pool.P0154.isum v 0 T
          + (∑ j : Fin P.D, (P.sl j : ℝ)) * c *
            (Real.sqrt T * Real.sqrt (2 * (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card + 1))
          + ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, max 0 (r i.1 i.2))
        + ∑ j ∈ univ.filter fine, P.xr j *
            ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, ((i.2 - P.E i.1 : ℕ) : ℝ) := by
  set b := Pool.P0223.bOf P ℓ ωs φ hD hLv hlev ω T
  set S' := ∑ j : Fin P.D, (P.sl j : ℝ)
  have hS0 : 0 ≤ S' := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  -- rewrite the double sum over (copy, round) as a sum over `Wall`, then by destination thread
  have hsum : ∑ x ∈ univ.filter (fun x => P.E x < T), ∑ t ∈ Ico (P.E x + 1) (b x),
        Pool.P0223.jmp P ℓ ωs φ ω x t * max 0 (Pool.P0223.lead P ℓ ω x t) =
      ∑ i ∈ Pool.P0223.Wall P ℓ ωs φ hD hLv hlev ω T,
        Pool.P0223.jmp P ℓ ωs φ ω i.1 i.2 * max 0 (Pool.P0223.lead P ℓ ω i.1 i.2) := by
    unfold Pool.P0223.Wall
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    have hbT : b x ≤ T := (Pool.P0223.win_facts P ℓ ωs φ hD hLv hlev ω T x hx.2).2.1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  show ∑ x ∈ univ.filter (fun x => P.E x < T), ∑ t ∈ Ico (P.E x + 1) (b x),
        Pool.P0223.jmp P ℓ ωs φ ω x t * max 0 (Pool.P0223.lead P ℓ ω x t) ≤ _
  rw [hsum, Pool.P0223.sum_wall_eq P ℓ ωs φ hD hLv hlev ω T hlay hfit,
    ← Finset.sum_filter_add_sum_filter_not univ fine]
  -- coarse threads: P0162's credit lemma
  have hcoarse := Pool.P0162.jump_cost_threads (fun i : ι × ℕ => P.E i.1) (fun i => i.2)
    (univ.filter (fun j => ¬ fine j))
    (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T) (fun u => bPol P ℓ ω u - aPol P ℓ ωs φ ω u) v ρ₀ S' c P.xr T hT hv
    hρ₀ hc hS0 hint ?_ ?_ (fun j _ => (hxr j).le) (fun i => Pool.P0223.jmp P ℓ ωs φ ω i.1 i.2)
    (fun i => Pool.P0223.lead P ℓ ω i.1 i.2) (fun i => r i.1 i.2) ?_ ?_
  rotate_left
  · intro j _ i hi
    unfold Pool.P0223.Wj Pool.P0223.Wall at hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi
    exact hi.1.1.1.2.le
  · intro j _ u
    exact Pool.P0223.mult_le P ℓ ωs φ hD hLv hlev ω T hlay hfit j u
  · intro j _ i hi
    exact Pool.P0223.jmp_bounds P ℓ ωs φ hD hLv hlev ω T hlay hfit hxr hanti j hi
  · intro j _ i hi
    unfold Pool.P0223.Wj Pool.P0223.Wall at hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hi
    obtain ⟨⟨⟨⟨hxT, htT⟩, hE, htb⟩, -⟩, -⟩ := hi
    have hw := (Pool.P0223.win_facts P ℓ ωs φ hD hLv hlev ω T i.1 hxT)
    have halg := hA i.1 i.2 htT.le (by omega)
      (fun u h1 h2 => (hw.2.2 u (by omega)).2 ⟨h1, by omega⟩)
    exact Pool.P0154.lead_le (fun u => bPol P ℓ ω u) (fun u => aPol P ℓ ωs φ ω u) (fun u => ℓr P ℓ u i.1)
      (P.E i.1) i.2 (r i.1 i.2) halg
  -- fine threads: trivial bound
  have hfine : ∑ j ∈ univ.filter fine, ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j,
        Pool.P0223.jmp P ℓ ωs φ ω i.1 i.2 * max 0 (Pool.P0223.lead P ℓ ω i.1 i.2) ≤
      ∑ j ∈ univ.filter fine, P.xr j *
        ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, ((i.2 - P.E i.1 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h0, h1⟩ := Pool.P0223.jmp_bounds P ℓ ωs φ hD hLv hlev ω T hlay hfit hxr hanti j hi
    have hl : max 0 (Pool.P0223.lead P ℓ ω i.1 i.2) ≤ ((i.2 - P.E i.1 : ℕ) : ℝ) :=
      max_le (Nat.cast_nonneg _) (lead_le_len P ℓ ω i.1 i.2)
    have hm0 : 0 ≤ max 0 (Pool.P0223.lead P ℓ ω i.1 i.2) := le_max_left _ _
    calc Pool.P0223.jmp P ℓ ωs φ ω i.1 i.2 * max 0 (Pool.P0223.lead P ℓ ω i.1 i.2)
        ≤ P.xr j * max 0 (Pool.P0223.lead P ℓ ω i.1 i.2) := mul_le_mul_of_nonneg_right h1 hm0
      _ ≤ P.xr j * ((i.2 - P.E i.1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hl (hxr j).le
  linarith

/-- **A jump window is short.** A jump into thread `j` at round `t` comes from a finer thread, and before `t` the copy
was only in threads `j+1, …, Θn`, each for at most its parent's epoch (P0171's occupancy): `t − E x ≤ Σ_{k ∈ [j+1, Θn]}
Bt(k−1)`. -/
theorem window_le_occ (ω : ℕ → RC P) (T : ℕ) (hlay : Pool.P0191.LayOK P.sl P.lay)
    (hfit : ∀ t < T, Fits P.Lv P.sl (sp P ℓ ω ωs φ t)) (hB : ∀ i, 0 < P.Bt i) (Θn : ℕ)
    (hΘ : ∀ x, P.thr0 x ≤ Θn) (j : Fin P.D) {i : ι × ℕ} (hi : i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j) :
    i.2 - P.E i.1 ≤ ∑ k ∈ Finset.Icc (j.1 + 1) Θn, P.Bt (k - 1) := by
  classical
  have hi2 := hi
  unfold Pool.P0223.Wj at hi2
  rw [Finset.mem_filter, Finset.mem_filter] at hi2
  obtain ⟨⟨hw, hne⟩, hk⟩ := hi2
  obtain ⟨h0, -, -, -⟩ := Pool.P0223.rates_wall P ℓ ωs φ hD hLv hlev ω T hlay hfit hw
  have hkj : curT P.E P.thr0 P.D P.Bt i.1 i.2 = j := by
    unfold Pool.P0223.key at hk; rw [dif_pos h0] at hk; rw [← hk]
  unfold Pool.P0223.Wall at hw
  rw [Finset.mem_filter] at hw
  obtain ⟨-, hE1, -⟩ := hw
  have hmono : curT P.E P.thr0 P.D P.Bt i.1 i.2 ≤ curT P.E P.thr0 P.D P.Bt i.1 (i.2 - 1) :=
    curT_mono (E := P.E) (thr0 := P.thr0) (D := P.D) (Bt := P.Bt) i.1 (by omega) (by omega)
  have hgt : j.1 + 1 ≤ curT P.E P.thr0 P.D P.Bt i.1 (i.2 - 1) := by
    have : curT P.E P.thr0 P.D P.Bt i.1 (i.2 - 1) ≠ curT P.E P.thr0 P.D P.Bt i.1 i.2 := fun h => hne h.symm
    omega
  have hmaps : ∀ u ∈ Finset.Ico (P.E i.1) i.2, curT P.E P.thr0 P.D P.Bt i.1 u ∈ Finset.Icc (j.1 + 1) Θn := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    rw [Finset.mem_Icc]
    constructor
    · exact hgt.trans (curT_mono (E := P.E) (thr0 := P.thr0) (D := P.D) (Bt := P.Bt) i.1 (by omega) hu.1)
    · exact (curT_le_thr0 (E := P.E) (thr0 := P.thr0) (D := P.D) (Bt := P.Bt) i.1 u).trans (hΘ i.1)
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Nat.card_Ico] at hcard
  rw [hcard]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1
  exact Pool.P0171.card_curT_eq_le (E := P.E) (thr0 := P.thr0) (D := P.D) (Bt := P.Bt) i.1 hk1 (hB _)
    (P.E i.1) i.2 le_rfl

open Classical in
/-- **The fine-thread part, by counts.** `Σ_{j ∈ fine} x_j·Σ_{(x,t) ∈ Wj} (t − E x) ≤
Σ_{j ∈ fine} x_j·S'·C_j·Σ_{k ∈ [j+1, Θn]} Bt(k−1)`, with `C_j = #{t < T : canonT t = j}` (P0223's jump count). Informally (CLAIMED, not
proved here): for dyadic epochs the inner sum is `≤ 2·Bt j` and `C_j·Bt j ≲ T`, so a fine thread costs `≲ 2S'·x_j·T`. -/
theorem fine_le (ω : ℕ → RC P) (T : ℕ) (hlay : Pool.P0191.LayOK P.sl P.lay)
    (hfit : ∀ t < T, Fits P.Lv P.sl (sp P ℓ ω ωs φ t)) (hxr : ∀ j, 0 ≤ P.xr j) (hB : ∀ i, 0 < P.Bt i) (Θn : ℕ)
    (hΘ : ∀ x, P.thr0 x ≤ Θn) (fine : Fin P.D → Prop) [DecidablePred fine] :
    ∑ j ∈ univ.filter fine, P.xr j *
        ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, ((i.2 - P.E i.1 : ℕ) : ℝ) ≤
      ∑ j ∈ univ.filter fine, P.xr j * ((∑ j : Fin P.D, (P.sl j : ℝ)) *
        ((range T).filter (fun t => canonT P.D P.Bt t = j)).card *
          ((∑ k ∈ Finset.Icc (j.1 + 1) Θn, P.Bt (k - 1) : ℕ) : ℝ)) := by
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hxr j)
  calc ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, ((i.2 - P.E i.1 : ℕ) : ℝ)
      ≤ ∑ _i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j,
          ((∑ k ∈ Finset.Icc (j.1 + 1) Θn, P.Bt (k - 1) : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i hi => by
          exact_mod_cast window_le_occ P ℓ ωs φ hD hLv hlev ω T hlay hfit hB Θn hΘ j hi
    _ = ((Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card : ℝ) *
          ((∑ k ∈ Finset.Icc (j.1 + 1) Θn, P.Bt (k - 1) : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Pool.P0223.card_Wj_le_canon P ℓ ωs φ hD hLv hlev ω T hlay hfit j) (Nat.cast_nonneg _)

open Classical in
/-- The non-absorbed part of the probing bound with the capped end term (P0239) and the credit split at `fine`:
capped end term + P0162's slack on the coarse threads + the trivial window bound on the fine threads + the cost
`S'·(Σ_{j ∈ fine} x_j)·(ρ₀ + V[0,T) + c√T)` of moving the fine threads' share of the coefficient back onto
`(BASE − ALG)[0,T)` (so the absorbed coefficient is P0228's `κ = S'·Σ_j x_j`). -/
noncomputable def restDsplit (fine : Fin P.D → Prop) [DecidablePred fine] (T : ℕ) (L : ℝ) (v : ℕ → ℝ) (ρ₀ c : ℝ)
    (r : ι → ℕ → ℝ) (ω : ℕ → RC P) : ℝ :=
  ∑ x ∈ univ.filter (fun x => P.E x < T),
      Pool.P0209.rateD P ℓ ωs φ ω (Pool.P0223.bOf P ℓ ωs φ hD hLv hlev ω T x - 1) x *
        min (Pool.P0223.MOfW P L (Pool.P0223.bOf P ℓ ωs φ hD hLv hlev ω T x) x + P.Bmin)
          ((Pool.P0223.bOf P ℓ ωs φ hD hLv hlev ω T x - P.E x : ℕ) : ℝ)
    + ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j * ((∑ j : Fin P.D, (P.sl j : ℝ)) * ρ₀ *
        (2 * (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card + 1)
      + (∑ j : Fin P.D, (P.sl j : ℝ)) * Pool.P0154.isum v 0 T
      + (∑ j : Fin P.D, (P.sl j : ℝ)) * c *
        (Real.sqrt T * Real.sqrt (2 * (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card + 1))
      + ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, max 0 (r i.1 i.2))
    + ∑ j ∈ univ.filter fine, P.xr j *
        ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, ((i.2 - P.E i.1 : ℕ) : ℝ)
    + (∑ j : Fin P.D, (P.sl j : ℝ)) * (∑ j ∈ univ.filter fine, P.xr j) *
        (ρ₀ + Pool.P0154.isum v 0 T + c * Real.sqrt T)

open Classical in
/-- **P0194's probing term, pathwise, with the capped end term and the split credit.** On fitting rounds and the
slot/`B̂` good events, given ALG's interval guarantees `hint` and `hA`:
`Σ_u Σ_s x_s(slotVal − bPol) ≤ κ·(BASE − ALG)[0,T) + restDsplit`, `κ = (Σ_j sl_j)(Σ_j x_j)` (P0228's multiplier). -/
theorem probe_pathD_split (rc0 : RC P) (ω : ℕ → RC P) (T : ℕ) (hT : 1 ≤ T) {L : ℝ} (hL : 0 < L)
    (hB : 0 < P.Bmin) (hlay : Pool.P0191.LayOK P.sl P.lay) (hxr : ∀ j, 0 < P.xr j)
    (hanti : ∀ i j : Fin P.D, i ≤ j → P.xr j ≤ P.xr i)
    (hcB : 0 ≤ P.cB) (hΛ0 : ∀ x c, 0 ≤ P.Λ x c)
    (hfit : ∀ t < T, Fits P.Lv P.sl (sp P ℓ ω ωs φ t))
    (hgS : ∀ x, Pool.P0158.GoodV (Pool.P0203.DS P ℓ ωs φ rc0 x) (Pool.P0203.gateS P ℓ ωs φ rc0 x)
      (Pool.P0203.rS P x) (Pool.P0158.rmax1 (Pool.P0203.rS P x)) L T (Pool.P0203.pre P ω T))
    (hgB : Pool.P0158.GoodV (Pool.P0216.DB P ℓ rc0) (fun _ _ => true) (fun _ => P.cB)
      (Pool.P0158.rmax1 (fun _ => P.cB)) L T (Pool.P0203.pre P ω T))
    (fine : Fin P.D → Prop) [DecidablePred fine]
    (v : ℕ → ℝ) (ρ₀ c : ℝ) (hv : ∀ u, 0 ≤ v u) (hρ₀ : 0 ≤ ρ₀) (hc : 0 ≤ c)
    (hint : ∀ a b, a ≤ b → b ≤ T →
      -Pool.P0154.isum (fun u => bPol P ℓ ω u - aPol P ℓ ωs φ ω u) a b ≤
        ρ₀ + Pool.P0154.isum v a b + c * Real.sqrt ((b : ℝ) - a))
    (r : ι → ℕ → ℝ)
    (hA : ∀ x t, t ≤ T → P.E x < t → (∀ u, P.E x ≤ u → u < t → x ∈ active P ℓ ω ωs φ u) →
      Pool.P0154.isum (fun u => aPol P ℓ ωs φ ω u) (P.E x) t ≤
        Pool.P0154.isum (fun u => ℓr P ℓ u x) (P.E x) t + r x t) :
    ∑ u ∈ range T, ∑ s : (Σ j : Fin P.D, Fin (P.sl j)), P.xr s.1 * (slotVal P ℓ ωs φ ω u s - bPol P ℓ ω u) ≤
      ((∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j : Fin P.D, P.xr j) *
          Pool.P0154.isum (fun u => bPol P ℓ ω u - aPol P ℓ ωs φ ω u) 0 T
        + restDsplit P ℓ ωs φ hD hLv hlev fine T L v ρ₀ c r ω := by
  have h1 := Pool.P0239.probe_pathD_cap P ℓ ωs φ rc0 hD hLv hlev ω T hL hB hlay hxr hanti hcB hΛ0 hfit hgS hgB
  have h2 := credit_D_split P ℓ ωs φ hD hLv hlev ω T hT hlay hfit hxr hanti fine v ρ₀ c hv hρ₀ hc hint r hA
  rw [Finset.sum_add_distrib] at h1
  have h3 := hint 0 T (Nat.zero_le T) le_rfl
  simp only [Nat.cast_zero, sub_zero] at h3
  set F := Pool.P0154.isum (fun u => bPol P ℓ ω u - aPol P ℓ ωs φ ω u) 0 T
  set S' := ∑ j : Fin P.D, (P.sl j : ℝ)
  have hS0 : 0 ≤ S' := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hsplit : ∑ j : Fin P.D, P.xr j =
      ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j + ∑ j ∈ univ.filter fine, P.xr j := by
    rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not univ fine P.xr).symm
  have hfx : 0 ≤ ∑ j ∈ univ.filter fine, P.xr j := Finset.sum_nonneg fun j _ => (hxr j).le
  have hshift : (S' * ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j) * F ≤
      (S' * ∑ j : Fin P.D, P.xr j) * F +
        S' * (∑ j ∈ univ.filter fine, P.xr j) * (ρ₀ + Pool.P0154.isum v 0 T + c * Real.sqrt T) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hS0 hfx)
    nlinarith
  unfold restDsplit
  linarith

open Classical in
/-- **`restDsplit` with the fine part in count form** (`fine_le` composed): on fitting rounds,
`restDsplit ≤ restDsplit − (fine window part) + Σ_{j∈fine} x_j·S'·C_j·Σ_{k∈[j+1,Θn]} Bt(k−1)`. -/
theorem restDsplit_le_count (ω : ℕ → RC P) (T : ℕ) (hlay : Pool.P0191.LayOK P.sl P.lay)
    (hfit : ∀ t < T, Fits P.Lv P.sl (sp P ℓ ω ωs φ t)) (hxr : ∀ j, 0 ≤ P.xr j) (hB : ∀ i, 0 < P.Bt i) (Θn : ℕ)
    (hΘ : ∀ x, P.thr0 x ≤ Θn) (fine : Fin P.D → Prop) [DecidablePred fine] (L : ℝ) (v : ℕ → ℝ) (ρ₀ c : ℝ)
    (r : ι → ℕ → ℝ) :
    restDsplit P ℓ ωs φ hD hLv hlev fine T L v ρ₀ c r ω ≤
      restDsplit P ℓ ωs φ hD hLv hlev fine T L v ρ₀ c r ω
        - ∑ j ∈ univ.filter fine, P.xr j *
            ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, ((i.2 - P.E i.1 : ℕ) : ℝ)
        + ∑ j ∈ univ.filter fine, P.xr j * ((∑ j : Fin P.D, (P.sl j : ℝ)) *
            ((range T).filter (fun t => canonT P.D P.Bt t = j)).card *
              ((∑ k ∈ Finset.Icc (j.1 + 1) Θn, P.Bt (k - 1) : ℕ) : ℝ)) := by
  have := fine_le P ℓ ωs φ hD hLv hlev ω T hlay hfit hxr hB Θn hΘ fine
  linarith

/-- **Consistency with P0239.** With no fine thread, `restDsplit` is P0239's `restDcap`. -/
theorem restDsplit_none (T : ℕ) (L : ℝ) (v : ℕ → ℝ) (ρ₀ c : ℝ) (r : ι → ℕ → ℝ) (ω : ℕ → RC P) :
    restDsplit P ℓ ωs φ hD hLv hlev (fun _ => False) T L v ρ₀ c r ω =
      Pool.P0239.restDcap P ℓ ωs φ hD hLv hlev T L v ρ₀ c r ω := by
  unfold restDsplit Pool.P0239.restDcap
  simp

variable (rc₀ : RC P)

open Classical in
/-- **P0233's `slot_expect_path` with the capped end term (P0239) and the split credit (`restDsplit`)** (P0194's probing term in expectation, P0217's `slotT`
form, fixed sampling/filter bits). With
`κ = (Σ_j sl_j)(Σ_j x_j)` and `X₁ = Σ_s x_s`:
`slotT ≤ κ·Σ_u E[bPol_u − aPol_u] + E[[G]·restD] + (X₁ + κ)·T·(P(overflow) + |ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L}
+ P(¬AlgOK))`, where `G` = no overflow ∧ P0203's slot good event (all copies) ∧ P0216's `B̂` good event ∧ `AlgOK`. -/
theorem slot_expect_split (fine : Fin P.D → Prop) [DecidablePred fine] (hL : P.IsLaw) (hN : 0 < P.N) (T : ℕ) (hT : 1 ≤ T) {L : ℝ} (hLp : 0 < L)
    (hB : 0 < P.Bmin) (hlay : Pool.P0191.LayOK P.sl P.lay) (hxr : ∀ j, 0 < P.xr j) (hxr1 : ∀ j, P.xr j ≤ 1)
    (hanti : ∀ i j : Fin P.D, i ≤ j → P.xr j ≤ P.xr i) (hcw : P.cB * P.wB = 1) (hΛ0 : ∀ x c, 0 ≤ P.Λ x c)
    (v : (ℕ → RC P) → ℕ → ℝ) (ρ₀ c : ℝ) (hv : ∀ ω u, 0 ≤ v ω u) (hρ₀ : 0 ≤ ρ₀) (hc : 0 ≤ c)
    (r : (ℕ → RC P) → ι → ℕ → ℝ) :
    ∑ u ∈ range T, ∑ ω' : Fin u → RC P, Pool.P0202.pw (wR P) ω' * Pool.P0228.probeU P ℓ ωs φ (extR P rc₀ ω') u ≤
      ((∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j : Fin P.D, P.xr j) *
          ∑ u ∈ range T, ∑ ω' : Fin u → RC P, Pool.P0202.pw (wR P) ω' *
            (bPol P ℓ (extR P rc₀ ω') u - aPol P ℓ ωs φ (extR P rc₀ ω') u)
        + ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω *
            (if (∀ t < T, Fits P.Lv P.sl (sp P ℓ (extR P rc₀ ω) ωs φ t)) ∧
                (∀ x, Pool.P0158.GoodV (Pool.P0203.DS P ℓ ωs φ rc₀ x) (Pool.P0203.gateS P ℓ ωs φ rc₀ x)
                  (Pool.P0203.rS P x) (Pool.P0158.rmax1 (Pool.P0203.rS P x)) L T ω) ∧
                Pool.P0158.GoodV (Pool.P0216.DB P ℓ rc₀) (fun _ _ => true) (fun _ => P.cB)
                  (Pool.P0158.rmax1 (fun _ => P.cB)) L T ω ∧
                Pool.P0228.AlgOK P ℓ ωs φ T (v (extR P rc₀ ω)) ρ₀ c (r (extR P rc₀ ω))
                  (extR P rc₀ ω)
              then restDsplit P ℓ ωs φ hD hLv hlev fine T L (v (extR P rc₀ ω)) ρ₀ c (r (extR P rc₀ ω))
                  (extR P rc₀ ω) else 0)
        + ((∑ s : (Σ j : Fin P.D, Fin (P.sl j)), P.xr s.1) + (∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j : Fin P.D, P.xr j)
            * T * ((∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω *
                (if ∀ t < T, Fits P.Lv P.sl (sp P ℓ (extR P rc₀ ω) ωs φ t) then 0 else 1))
              + Fintype.card ι * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L))
              + 2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L)
              + ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω *
                (if Pool.P0228.AlgOK P ℓ ωs φ T (v (extR P rc₀ ω)) ρ₀ c (r (extR P rc₀ ω))
                  (extR P rc₀ ω) then 0 else 1)) := by
  set κ := (∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j : Fin P.D, P.xr j with hκdef
  have hκ : 0 ≤ κ := mul_nonneg (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
    (Finset.sum_nonneg fun j _ => (hxr j).le)
  have hcB : 0 ≤ P.cB := by linarith [(Pool.P0216.cB_ge_one P hL hcw).1]
  set Fit : (Fin T → RC P) → Prop := fun ω => ∀ t < T, Fits P.Lv P.sl (sp P ℓ (extR P rc₀ ω) ωs φ t)
  set GS : (Fin T → RC P) → Prop := fun ω => ∀ x, Pool.P0158.GoodV (Pool.P0203.DS P ℓ ωs φ rc₀ x)
    (Pool.P0203.gateS P ℓ ωs φ rc₀ x) (Pool.P0203.rS P x) (Pool.P0158.rmax1 (Pool.P0203.rS P x)) L T ω
  set GB : (Fin T → RC P) → Prop := fun ω => Pool.P0158.GoodV (Pool.P0216.DB P ℓ rc₀) (fun _ _ => true)
    (fun _ => P.cB) (Pool.P0158.rmax1 (fun _ => P.cB)) L T ω
  set GA : (Fin T → RC P) → Prop := fun ω => Pool.P0228.AlgOK P ℓ ωs φ T (v (extR P rc₀ ω)) ρ₀ c (r (extR P rc₀ ω))
                  (extR P rc₀ ω)
  have hstep := Pool.P0228.slot_expect_of P ℓ ωs φ rc₀ hL hN T κ hκ (fun ω => Fit ω ∧ GS ω ∧ GB ω ∧ GA ω)
    (fun ω => restDsplit P ℓ ωs φ hD hLv hlev fine T L (v (extR P rc₀ ω)) ρ₀ c (r (extR P rc₀ ω))
                  (extR P rc₀ ω)) ?_
  · refine hstep.trans ?_
    have hX : 0 ≤ (∑ s : (Σ j : Fin P.D, Fin (P.sl j)), P.xr s.1) + κ :=
      add_nonneg (Finset.sum_nonneg fun s _ => (hxr s.1).le) hκ
    have hcoef : 0 ≤ ((∑ s : (Σ j : Fin P.D, Fin (P.sl j)), P.xr s.1) + κ) * T := mul_nonneg hX (Nat.cast_nonneg _)
    -- union bound for the bad event
    have hunion : ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω * (if Fit ω ∧ GS ω ∧ GB ω ∧ GA ω then 0 else 1) ≤
        (∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω * (if Fit ω then 0 else 1))
          + Fintype.card ι * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L))
          + 2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L)
          + ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω * (if GA ω then 0 else 1) := by
      have hS : ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω * (if GS ω then 0 else 1) ≤
          Fintype.card ι * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L)) := by
        have h := Pool.P0203.prob_not_goodDS_all P ℓ ωs φ rc₀ hL hN hD hLv hlev hlay hxr hxr1 hLp T
        simp_rw [Pool.P0228.wgt_eq_pw P hL hN] at h
        exact h
      have hBd : ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω * (if GB ω then 0 else 1) ≤
          2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L) := by
        have h := Pool.P0216.prob_not_goodB P ℓ rc₀ hL hN hcw hLp T
        simp_rw [Pool.P0228.wgt_eq_pw P hL hN] at h
        exact h
      have hpt : ∀ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω * (if Fit ω ∧ GS ω ∧ GB ω ∧ GA ω then 0 else 1) ≤
          Pool.P0202.pw (wR P) ω * (if Fit ω then 0 else 1) + Pool.P0202.pw (wR P) ω * (if GS ω then 0 else 1)
            + Pool.P0202.pw (wR P) ω * (if GB ω then 0 else 1) + Pool.P0202.pw (wR P) ω * (if GA ω then 0 else 1) := by
        intro ω
        have hp := Pool.P0228.pw_nonneg P hL ω
        rw [← mul_add, ← mul_add, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hp
        by_cases h1 : Fit ω <;> by_cases h2 : GS ω <;> by_cases h3 : GB ω <;> by_cases h4 : GA ω <;>
          simp only [h1, h2, h3, h4, and_self, and_true, and_false, ite_true, ite_false] <;>
          norm_num
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T → RC P))) fun ω _ => hpt ω
      simp only [Finset.sum_add_distrib] at hsum
      linarith
    have := mul_le_mul_of_nonneg_left hunion hcoef
    linarith
  · -- the pathwise bound on the good event
    rintro ω ⟨hfit, hgS, hgB, hint, hA⟩
    have hpre := Pool.P0228.pre_extR P rc₀ ω
    have h := probe_pathD_split P ℓ ωs φ hD hLv hlev rc₀ (extR P rc₀ ω) T hT hLp hB hlay
      hxr hanti hcB hΛ0 hfit (by rw [hpre]; exact hgS) (by rw [hpre]; exact hgB) fine (v (extR P rc₀ ω)) ρ₀ c (hv _)
      hρ₀ hc hint (r (extR P rc₀ ω)) hA
    unfold Pool.P0228.probeU
    unfold Pool.P0154.isum at h
    beta_reduce at h
    rw [Finset.range_eq_Ico] at h ⊢
    rw [hκdef]
    linarith

end Pool.P0256
