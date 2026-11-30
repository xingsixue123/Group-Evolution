import Pool.P0124.Whp

/-!
# Main theorem: high-probability regret of subsampled play

* `term2`: the learning-round regret term `rL − Ll` is `≥ B` with at most `H` learning rounds w.p. `≤ δA`
  (mixture identity + compression + the hypothesis on the compressed sequences).
* `whp_Sub`: the assembled bound with free Freedman parameters `κ₁ ∈ (0,1]`, `κ₃ ∈ (0,γ]`.
* `whp_Sub_tuned`: the bound in the same `WhpRegret` form as the hypothesis, with deviation `4√(T log(1/δ)/γ)`.
-/

open Pool.P0001 Pool.P0012 Pool.P0023 Pool.P0055 Finset Real Pool.P0114
open scoped ENNReal

namespace Pool.P0124

variable {n : ℕ}

/-- Along a flag path (up to round `T`), the ghost holds the number of flagged rounds and the loss of arm `i` on
them. -/
lemma gpath_lghost (ℓ : LossSeq n) (i : Fin n) (T : ℕ) (f : ℕ → Bool) :
    ∀ t, t ≤ T → (gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) f t).1.val = cnt f t ∧
      (gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) f t).2.val ≤
        (gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) f t).1.val ∧
      (((gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) f t).2.val : ℕ) : ℝ) =
        ∑ u ∈ range t, (if f u then ((ℓ u i).toNat : ℝ) else 0) := by
  intro t
  induction t with
  | zero => intro _; simp [gpath, cnt]
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hc := cnt_le f t
    simp only [gpath, Finset.sum_range_succ]
    by_cases hf : f t = true
    · have hm : (gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) f t).1.val + 1 ≤ T := by omega
      have hl : (gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) f t).2.val + 1 ≤ T := by omega
      simp only [lghost, hf, ite_true, cnt]
      refine ⟨by rw [clockSucc_val _ hm, h1], ?_, ?_⟩
      · rw [clockSucc_val _ hm]
        split_ifs
        · rw [clockSucc_val _ hl]; omega
        · omega
      · split_ifs with hi
        · rw [clockSucc_val _ hl]; push_cast; rw [h3, hi]; simp
        · rw [h3]; simp [hi]
    · have hf' : f t = false := by simpa using hf
      simp only [lghost, hf', Bool.false_eq_true, ite_false, cnt]
      exact ⟨h1, h2, by rw [h3]; simp⟩

/-- The loss of arm `i` on the flagged rounds is its cumulative loss on the compressed sequence. -/
lemma flagged_loss_eq (ℓ : LossSeq n) (f : ℕ → Bool) (t : ℕ) (i : Fin n) :
    ∑ u ∈ range t, (if f u then ((ℓ u i).toNat : ℝ) else 0) = cumLoss (compress ℓ f t) (cnt f t) i := by
  rw [cumLoss, ← sum_flag_reindex f (fun k => ((compress ℓ f t k i).toNat : ℝ)) t]
  refine Finset.sum_congr rfl fun u hu => ?_
  split_ifs with h
  · rw [compress_at_flag ℓ f u t (Finset.mem_range.1 hu) h]
  · rfl

section Main

variable (A : Machine n) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {R T H : ℕ} (ℓ : LossSeq n) (i : Fin n)

/-- **The learning-round term.** -/
theorem term2 (hA : A.IsHomogeneous) {B δA : ℝ} (hW : WhpRegret A R H i B δA) {t : ℕ} (htT : t ≤ T) :
    probP (Nan A γ h0 h1 R T ℓ i) ℓ t
      (fun x => B ≤ (x.1.1.2.val : ℝ) - (x.1.2.2.val : ℝ) ∧ x.1.2.1.val ≤ H) ≤ δA := by
  have hδA : 0 ≤ δA := by
    have := hW.2 ℓ 0 (Nat.zero_le H)
    exact le_trans (by rw [probGe_eq_probP]; exact probP_nonneg _ _ _ _) this
  rw [← probP_lump (Nan A γ h0 h1 R T ℓ i) (Nin A γ h0 h1 R T ℓ i) Prod.fst ℓ t
    (stateDist_fst A γ h0 h1 R T ℓ i t) (fun y => B ≤ (y.1.2.val : ℝ) - (y.2.2.val : ℝ) ∧ y.2.1.val ≤ H)]
  rw [probP_def]
  rw [show (∑ y : (Nin A γ h0 h1 R T ℓ i).State, _) =
    ∑ y : (A.State × Fin (R + 1)) × (Fin (T + 1) × Fin (T + 1)), _ from rfl, Fintype.sum_prod_type]
  have key : ∀ (p : A.State × Fin (R + 1)) (g : Fin (T + 1) × Fin (T + 1)),
      (((Nin A γ h0 h1 R T ℓ i).stateDist ℓ t : PMF ((A.State × Fin (R + 1)) × (Fin (T + 1) × Fin (T + 1))))
        (p, g)).toReal =
      ∑ F : Fin t → Bool, wt γ F * ((runF (withLoss A R) ℓ (ext F) t) p).toReal *
        (if g = gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) (ext F) t then 1 else 0) :=
    fun p g => stateDist_SubC_toReal (withLoss A R) γ h0 h1 _ (0, 0) (lghost ℓ i T) ℓ t p g
  simp only [key, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_comm)]
  -- collapse the ghost sum and swap the flag sum outside
  have hcol : ∀ p : A.State × Fin (R + 1), ∑ F : Fin t → Bool, ∑ g : Fin (T + 1) × Fin (T + 1),
      wt γ F * ((runF (withLoss A R) ℓ (ext F) t) p).toReal *
        (if g = gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) (ext F) t then 1 else 0) *
        (if B ≤ (p.2.val : ℝ) - (g.2.val : ℝ) ∧ g.1.val ≤ H then 1 else 0) =
      ∑ F : Fin t → Bool, wt γ F * (((runF (withLoss A R) ℓ (ext F) t) p).toReal *
        (if B ≤ (p.2.val : ℝ) - ((gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) (ext F) t).2.val : ℝ) ∧
          (gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) (ext F) t).1.val ≤ H then 1 else 0)) := by
    intro p
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.sum_eq_single (gpath ((0, 0) : Fin (T + 1) × Fin (T + 1)) (lghost ℓ i T) (ext F) t)
      (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, mul_one]
    ring
  rw [Finset.sum_congr rfl fun p _ => hcol p, Finset.sum_comm]
  calc _ ≤ ∑ F : Fin t → Bool, wt γ F * δA := by
        refine Finset.sum_le_sum fun F _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg h0 h1 F)
        obtain ⟨g1, -, g3⟩ := gpath_lghost ℓ i T (ext F) t htT
        rw [g3, flagged_loss_eq, g1]
        by_cases hH : cnt (ext F) t ≤ H
        · have hrun := runF_eq_stateDist (withLoss A R) (withLoss_isHomogeneous A R hA) ℓ (ext F) t
          rw [hrun]
          have := hW.2 (compress ℓ (ext F) t) (cnt (ext F) t) hH
          unfold probGe at this
          refine le_trans (le_of_eq ?_) this
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1
          simp only [hH, and_true]
        · simp only [hH, and_false, ite_false, mul_zero, Finset.sum_const_zero]
          exact hδA
    _ = δA := by rw [← Finset.sum_mul, sum_wt, one_mul]

/-- **High-probability regret of subsampled play** (free Freedman parameters). -/
theorem whp_Sub (hA : A.IsHomogeneous) (hγ : 0 < γ) (hRT : T ≤ R) {B δA δ κ₁ κ₃ : ℝ}
    (hW : WhpRegret A R H i B δA) (hδ : 0 < δ) (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1) (hκ₃ : 0 < κ₃) (hκ₃γ : κ₃ ≤ γ)
    (hH : 2 * γ * T + log (1 / δ) ≤ H) {t : ℕ} (htT : t ≤ T) :
    probGe (withLoss (Sub A γ h0 h1) R) ℓ t (fun p => ((p.2 : ℕ) : ℝ) - cumLoss ℓ t i)
      (B / γ + (κ₁ * (t / γ) + log (1 / δ) / κ₁) + (κ₃ * (t / γ) + log (1 / δ) / κ₃)) ≤ δA + 3 * δ := by
  set L := log (1 / δ)
  set D₁ := κ₁ * (t / γ) + L / κ₁
  set D₃ := κ₃ * (t / γ) + L / κ₃
  rw [probGe_lump (Nan A γ h0 h1 R T ℓ i) (withLoss (Sub A γ h0 h1) R) (proj A γ h0 h1 R T ℓ i) ℓ t
    (stateDist_proj A γ h0 h1 R T ℓ i t), probGe_eq_probP]
  set N := Nan A γ h0 h1 R T ℓ i
  have hsplit := probP_le_add N ℓ t
    (fun x => B / γ + D₁ + D₃ ≤ ((proj A γ h0 h1 R T ℓ i x).2.val : ℝ) - cumLoss ℓ t i)
    (fun x => D₁ ≤ Z1 A h0 h1 R T ℓ i t x)
    (fun x => B ≤ (x.1.1.2.val : ℝ) - (x.1.2.2.val : ℝ) ∨ D₃ ≤ Z3 A h0 h1 R T ℓ i t x) (by
      intro x _ hx
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      have hdiv : ((x.1.1.2.val : ℝ) - (x.1.2.2.val : ℝ)) / γ < B / γ := div_lt_div_of_pos_right c2 hγ
      have e : ((proj A γ h0 h1 R T ℓ i x).2.val : ℝ) - cumLoss ℓ t i =
          Z1 A h0 h1 R T ℓ i t x + ((x.1.1.2.val : ℝ) - (x.1.2.2.val : ℝ)) / γ + Z3 A h0 h1 R T ℓ i t x := by
        simp only [Z1, Z3, proj]; field_simp; ring
      linarith)
  have hsplit2 := probP_le_add N ℓ t
    (fun x => B ≤ (x.1.1.2.val : ℝ) - (x.1.2.2.val : ℝ) ∨ D₃ ≤ Z3 A h0 h1 R T ℓ i t x)
    (fun x => B ≤ (x.1.1.2.val : ℝ) - (x.1.2.2.val : ℝ)) (fun x => D₃ ≤ Z3 A h0 h1 R T ℓ i t x)
    (fun _ _ hx => hx)
  have hsplit3 := probP_le_add N ℓ t (fun x => B ≤ (x.1.1.2.val : ℝ) - (x.1.2.2.val : ℝ))
    (fun x => B ≤ (x.1.1.2.val : ℝ) - (x.1.2.2.val : ℝ) ∧ x.1.2.1.val ≤ H) (fun x => H < x.1.2.1.val)
    (fun x _ hx => by
      by_cases hm : x.1.2.1.val ≤ H
      · exact Or.inl ⟨hx, hm⟩
      · exact Or.inr (by omega))
  have h2 := term2 A h0 h1 ℓ i hA hW htT
  have hZ1 : probP N ℓ t (fun x => D₁ ≤ Z1 A h0 h1 R T ℓ i t x) ≤ δ := by
    refine le_trans (probP_mono N ℓ t _ (fun x => 0 + L / κ₁ ≤ Z1 A h0 h1 R T ℓ i t x - κ₁ * (t / γ))
      (fun x _ hx => by simp only [D₁] at hx; linarith)) ?_
    rw [← probGe_eq_probP]
    exact freedman_Z1 A h0 h1 R T ℓ i hγ hRT htT hκ₁ hκ₁1 hδ
  have hZ3 : probP N ℓ t (fun x => D₃ ≤ Z3 A h0 h1 R T ℓ i t x) ≤ δ := by
    refine le_trans (probP_mono N ℓ t _ (fun x => 0 + L / κ₃ ≤ Z3 A h0 h1 R T ℓ i t x - κ₃ * (t / γ))
      (fun x _ hx => by simp only [D₃] at hx; linarith)) ?_
    rw [← probGe_eq_probP]
    exact freedman_Z3 A h0 h1 R T ℓ i hγ hRT htT hκ₃ hκ₃γ hδ
  have hZm : probP N ℓ t (fun x => H < x.1.2.1.val) ≤ δ := by
    refine le_trans (probP_mono N ℓ t _ (fun x => 0 + L / 1 ≤ Zm A h0 h1 R T ℓ i t x - 1 * (γ * t))
      (fun x _ hx => ?_)) ?_
    · simp only [Zm]
      have hx' : (H : ℝ) + 1 ≤ (x.1.2.1.val : ℝ) := by exact_mod_cast hx
      have ht' : (t : ℝ) ≤ T := by exact_mod_cast htT
      have : γ * t ≤ γ * T := mul_le_mul_of_nonneg_left ht' hγ.le
      linarith
    · rw [← probGe_eq_probP]
      exact freedman_Zm A h0 h1 R T ℓ i hγ hRT htT hδ
  linarith

/-- `probGe` is antitone in the threshold. -/
lemma probGe_anti' (M : Machine n) (t : ℕ) (f : M.State → ℝ) {c c' : ℝ} (h : c ≤ c') :
    probGe M ℓ t f c' ≤ probGe M ℓ t f c := by
  rw [probGe_eq_probP, probGe_eq_probP]
  exact probP_mono M ℓ t _ _ (fun _ _ hx => le_trans h hx)

/-- **High-probability regret of subsampled play, tuned** (`κ₁ = κ₃ = √(γ log(1/δ)/T)`): if `A` is homogeneous with
`WhpRegret A R H i B δA`, then `Sub A γ` satisfies `WhpRegret` up to horizon `T` with
`B/γ + 4√(T log(1/δ)/γ)` and failure probability `δA + 3δ`, provided `T ≤ R`, `0 < log(1/δ) ≤ γT` and
`H ≥ 2γT + log(1/δ)`. -/
theorem whp_Sub_tuned (hA : A.IsHomogeneous) (hγ : 0 < γ) (hRT : T ≤ R) {B δA δ : ℝ}
    (hW : WhpRegret A R H i B δA) (hδ : 0 < δ) (hL0 : 0 < log (1 / δ)) (hLT : log (1 / δ) ≤ γ * T)
    (hH : 2 * γ * T + log (1 / δ) ≤ H) :
    WhpRegret (Sub A γ h0 h1) R T i (B / γ + 4 * √(T * log (1 / δ) / γ)) (δA + 3 * δ) := by
  refine ⟨hRT, fun ℓ t htT => ?_⟩
  set L := log (1 / δ)
  have hT : (0 : ℝ) < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h; simp at hLT; linarith
    · exact_mod_cast h
  set κ := √(γ * L / T)
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκsq : κ ^ 2 = γ * L / T := Real.sq_sqrt (by positivity)
  have hκγ : κ ≤ γ := by
    rw [show κ = √(γ * L / T) from rfl]
    calc √(γ * L / T) ≤ √(γ ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [div_le_iff₀ hT]; nlinarith
      _ = γ := Real.sqrt_sq hγ.le
  have hκ1 : κ ≤ 1 := hκγ.trans h1
  refine le_trans (probGe_anti' ℓ _ t _ ?_) (whp_Sub A h0 h1 ℓ i hA hγ hRT hW hδ hκ hκ1 hκ hκγ hH htT)
  -- each Freedman deviation is at most 2√(T L/γ)
  have ht' : (t : ℝ) ≤ T := by exact_mod_cast htT
  have hS : 0 < √(T * L / γ) := Real.sqrt_pos.2 (by positivity)
  have hSsq : √(T * L / γ) ^ 2 = T * L / γ := Real.sq_sqrt (by positivity)
  have hprod : κ * √(T * L / γ) = L := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show γ * L / T * (T * L / γ) = L ^ 2 by field_simp]
    exact Real.sqrt_sq hL0.le
  have hD : κ * (t / γ) + L / κ ≤ 2 * √(T * L / γ) := by
    have e1 : κ * (T / γ) = √(T * L / γ) := by
      have e0 : κ * (T / γ) * κ = √(T * L / γ) * κ := by
        rw [show κ * (T / γ) * κ = κ ^ 2 * (T / γ) by ring, hκsq, mul_comm (√(T * L / γ)) κ, hprod]
        field_simp
      exact mul_right_cancel₀ hκ.ne' e0
    have e2 : L / κ = √(T * L / γ) := by
      rw [div_eq_iff hκ.ne', mul_comm]; exact hprod.symm
    have : κ * (t / γ) ≤ κ * (T / γ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht' hγ.le) hκ.le
    linarith
  linarith

end Main

end Pool.P0124
