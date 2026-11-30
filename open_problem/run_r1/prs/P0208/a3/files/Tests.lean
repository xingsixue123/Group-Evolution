import Pool.P0208.Tails
import Pool.P0203.Tests

/-! Tests for the slot tails, on P0203's instance `parL` (P0194's test instance with `Lv = 2`: one copy, one thread
with one slot, `x = 1/2`). -/

open Finset Pool.P0001 Pool.P0194 Pool.P0203 Pool.P0203.Tests Pool.P0208

namespace Pool.P0208.Tests

/-- The bridge to P0186 instantiates (the level hypotheses hold for `parL`). -/
theorem presAct_iff_parL (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool)
    (s s' : ℕ) :
    Pool.P0186.PresAct parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
      (Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω) parL.lay (zc parL ω)) ∅
      (fun _ => true) φ 0 s s' ↔ ∀ u, s ≤ u → u < s' → (0 : Fin 1) ∈ active parL ℓ ω (fun _ => true) φ u :=
  presAct_iff parL ℓ ω (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) 0 s s'

/-- **The rate-floor width, numerically**: with `x = 1/2 = xmin` and `L = 1`, the width on an interval of length
`4` is at most `2√8 + 4`. -/
theorem widV_len_parL (s : ℕ) :
    Pool.P0158.widV (∑ u ∈ Ico s (s + 4), rS parL 0 u) (Pool.P0158.rmax1 (rS parL 0) s (s + 4)) 1 ≤
      2 * √(1 * (((s + 4 - s : ℕ) : ℝ) / (1 / 2))) + 2 * 1 / (1 / 2) :=
  widV_le_len parL 0 (xmin := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun _ => le_rfl) s (s + 4)

/-- `rS_le` is tight on `parL`: the round range of the copy is exactly `1/x = 2`. -/
theorem rS_parL (u : ℕ) : rS parL 0 u = 2 := by
  have h0 : Pool.P0065.curT parL.E parL.thr0 parL.D parL.Bt 0 u = 0 :=
    Nat.le_zero.1 (Pool.P0065.curT_le_thr0 (E := parL.E) (thr0 := parL.thr0) (D := parL.D) (Bt := parL.Bt) 0 u)
  simp only [rS, Pool.P0191.rC, Pool.P0191.xrN, h0]
  norm_num

/-- **Negative control for the floor**: a floor above the actual rate is not admissible (`xmin = 1` fails
`xmin ≤ x = 1/2`), and indeed `rS = 2 > 1 = 1/xmin`, so `rS_le`'s conclusion fails without its hypothesis. -/
theorem floor_needed : ¬ ((1 : ℝ) ≤ parL.xr 0) ∧ ¬ (rS parL 0 0 ≤ 1 / 1) := by
  refine ⟨by norm_num, ?_⟩
  rw [rS_parL]; norm_num

/-! ### Positive control for the main theorems: the good event and `Fits` hold on `parL` -/


/-- A gated running sum of increments bounded by `c` in absolute value is at most `t·c`. -/
theorem abs_runSum_gD_le {Z : Type} (D : (s : ℕ) → (Fin (s + 1) → Z) → ℝ) (gate : (s : ℕ) → (Fin s → Z) → Bool)
    {c : ℝ} (hc : 0 ≤ c) (hD : ∀ s ω, |D s ω| ≤ c) (a b : ℕ) :
    ∀ t (ω : Fin t → Z), |Pool.P0092.runSum (Pool.P0139.gD D gate a b) t ω| ≤ t * c
  | 0, _ => by simp [Pool.P0092.runSum]
  | t + 1, ω => by
    simp only [Pool.P0092.runSum]
    have ih := abs_runSum_gD_le D gate hc hD a b t (Fin.init ω)
    have h1 : |Pool.P0139.gD D gate a b t ω| ≤ c := by
      unfold Pool.P0139.gD; split_ifs
      · exact hD t ω
      · simpa using hc
    calc _ ≤ |Pool.P0092.runSum (Pool.P0139.gD D gate a b) t (Fin.init ω)| + |Pool.P0139.gD D gate a b t ω| :=
          abs_add_le _ _
      _ ≤ t * c + c := add_le_add ih h1
      _ = ((t + 1 : ℕ) : ℝ) * c := by push_cast; ring

/-- On `parL` every gated slot error is in `[−2, 2]` (P0203's `incrV_DS`: range `rS = 2`). -/
theorem abs_DS_le (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (rc0 : RC parL) (c : Fin 1)
    (u : ℕ) (ω : Fin (u + 1) → RC parL) : |DS parL ℓ (fun _ => true) φ rc0 c u ω| ≤ 2 := by
  have hc : c = 0 := Subsingleton.elim _ _
  subst hc
  obtain ⟨hI, hlow⟩ := incrV_DS parL ℓ (fun _ => true) φ rc0 isLaw_parL (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) layOK_parL (fun _ => by norm_num) (fun _ => by norm_num) 0
  have e : ω = Fin.snoc (Fin.init ω) (ω (Fin.last u)) := (Fin.snoc_init_self ω).symm
  rw [e]
  have h1 := hI.up u (Fin.init ω) (ω (Fin.last u))
  have h2 := hlow u (Fin.init ω) (ω (Fin.last u))
  rw [rS_parL] at h1 h2
  exact abs_le.2 ⟨h2, h1⟩

/-- **The good event holds deterministically on `parL` when `L > T`**: every gated sum over `[a, b) ⊆ [0, T)` is at
most `2T < 2L ≤ widV`. -/
theorem goodV_parL (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (rc0 : RC parL) (c : Fin 1)
    {L : ℝ} (T : ℕ) (hLT : (T : ℝ) < L) (ω : Fin T → RC parL) :
    Pool.P0158.GoodV (DS parL ℓ (fun _ => true) φ rc0 c) (gateS parL ℓ (fun _ => true) φ rc0 c) (rS parL c)
      (Pool.P0158.rmax1 (rS parL c)) L T ω := by
  intro a b _ _
  have h := abs_runSum_gD_le (DS parL ℓ (fun _ => true) φ rc0 c) (gateS parL ℓ (fun _ => true) φ rc0 c)
    (by norm_num) (abs_DS_le ℓ φ rc0 c) a b T ω
  have hL0 : 0 < L := lt_of_le_of_lt (Nat.cast_nonneg T) hLT
  have hρ : 1 ≤ Pool.P0158.rmax1 (rS parL c) a b := le_max_left _ _
  have hs : 0 ≤ √((∑ s ∈ Ico a b, rS parL c s) * L) := Real.sqrt_nonneg _
  unfold Pool.P0158.widV
  nlinarith

/-- All threads fit on `parL` (one copy, one slot per thread). -/
theorem fits_parL (sp : ℕ → ℕ → Finset (Fin 1)) : Pool.P0176.Fits parL.Lv parL.sl sp := by
  intro j
  show (Pool.P0176.blockMem parL.Lv sp j).card ≤ 1
  calc (Pool.P0176.blockMem parL.Lv sp j).card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
    _ = 1 := by simp

/-- The sampled copy is active at round `0` on `parL`. -/
theorem active0 (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ active parL ℓ ω (fun _ => true) φ 0 := by
  have hm : (0 : Fin 1) ∈ Pool.P0095.members parL.D parL.Lv (sp parL ℓ ω (fun _ => true) φ 0) := by
    simp [sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
      Pool.P0065.newAtT, Pool.P0095.members]
    exact ⟨0, by norm_num, by simp⟩
  have ha : (pool parL ℓ ω (fun _ => true) φ 0).aux = ∅ := rfl
  unfold active
  rw [Finset.mem_sdiff, ha]
  exact ⟨hm, Finset.notMem_empty _⟩

/-- **Positive control for `tails_of_good`** on a nonempty interval: on `parL`, horizon `T = 1`, `L = 2`, the copy
active at round `0`: both tails hold on `[0, 1)` (all hypotheses discharged). -/
theorem tails_parL (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (rc0 : RC parL) :
    ∑ u ∈ Ico 0 1, ℓr parL ℓ u 0 ≤ ∑ u ∈ Ico 0 1, Pool.P0105.incrOf (dat parL ℓ ω (fun _ => true) φ) u 0 +
        Pool.P0158.widV (∑ u ∈ Ico 0 1, rS parL 0 u) (Pool.P0158.rmax1 (rS parL 0) 0 1) 2 ∧
      ∑ u ∈ Ico 0 1, Pool.P0105.incrOf (dat parL ℓ ω (fun _ => true) φ) u 0 ≤ ∑ u ∈ Ico 0 1, ℓr parL ℓ u 0 +
        Pool.P0158.widV (∑ u ∈ Ico 0 1, rS parL 0 u) (Pool.P0158.rmax1 (rS parL 0) 0 1) 2 :=
  tails_of_good parL ℓ ω (fun _ => true) φ rc0 0 1 (goodV_parL ℓ φ rc0 0 1 (by norm_num) _)
    (fun u _ => fits_parL _) (by norm_num) le_rfl
    (fun u h1 h2 => by
      have : u = 0 := by omega
      subst this; exact active0 ℓ ω φ)

end Pool.P0208.Tests
