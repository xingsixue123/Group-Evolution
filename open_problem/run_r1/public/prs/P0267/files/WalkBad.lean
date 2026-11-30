import Pool.P0250.WalkParam
import Pool.P0259.LevelSplit

/-!
# Per-thread bad counts for P0250's walk weight

`walkW A B Bt D ρ nb` (P0250) charges the bad epoch starts `nb (j−1)` of thread `j−1` at thread `j`'s scale
`ρ(A + B√(Bt j))`. Here:
* `nBadB_le`: pathwise, thread `j` has at most `T / Bt j + 1` bad epoch starts (they are multiples of `Bt j` below `T`);
* `walkW_le_count`: if every count is `≤ T/Bt j + 1` and `≤ K`, then
  `walkW ≤ D·max(ρ,1)·(A·K + B·(√(T·K) + √(Bt 0)))` (each thread: `√(Bt j)·min(T/Bt j + 1, K) ≤ √(T·K) + √(Bt j)`);
* `exp_walkW_le`: the same in expectation over any finite weights summing to `1`, with `K = E[Σ_{k<D} nb_k]` (the
  expected TOTAL bad count, e.g. P0185/P0197's count), since `walkW` is linear in the counts.
-/

open Finset

namespace Pool.P0267

/-- **Bad epoch starts of thread `j` are at most the epoch starts below `T`.** -/
theorem nBadB_le (T : ℕ) (B : ℕ → ℕ) (t : ℕ → ℕ → Pool.P0135.Out) (j : ℕ) (hpos : 0 < B j) :
    Pool.P0135.nBadB T B t j ≤ T / B j + 1 := by
  unfold Pool.P0135.nBadB
  refine le_trans (Finset.card_le_card fun s hs => ?_) (Pool.P0259.card_dvd_range_le T (B j) hpos)
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, hs.2.1⟩

/-- The real form: `(nBadB : ℝ) ≤ T / Bt j + 1`. -/
theorem nBadB_le_real (T : ℕ) (B : ℕ → ℕ) (t : ℕ → ℕ → Pool.P0135.Out) (j : ℕ) (hpos : 0 < B j) :
    (Pool.P0135.nBadB T B t j : ℝ) ≤ (T : ℝ) / B j + 1 := by
  have h := nBadB_le T B t j hpos
  have h2 : ((T / B j : ℕ) : ℝ) ≤ (T : ℝ) / B j := Nat.cast_div_le
  have : (Pool.P0135.nBadB T B t j : ℝ) ≤ ((T / B j + 1 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- `√b·min(T/b + 1, K) ≤ √(T·K) + √b` for `b > 0`, `K ≥ 0`. -/
theorem sqrt_mul_min_le {b T K x : ℝ} (hb : 0 < b) (hT : 0 ≤ T) (hK : 0 ≤ K) (hx0 : 0 ≤ x)
    (hx1 : x ≤ T / b + 1) (hx2 : x ≤ K) : √b * x ≤ √(T * K) + √b := by
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hbb : √b * √b = b := Real.mul_self_sqrt hb.le
  -- split x = y + z with y ≤ T/b, y ≤ K
  by_cases hxT : x ≤ T / b
  · -- √b·x ≤ √(T·K): (√b x)² = b x² ≤ b·(T/b)·K = T·K
    have h1 : (√b * x) ^ 2 ≤ T * K := by
      have : x * x ≤ (T / b) * K := mul_le_mul hxT hx2 hx0 (div_nonneg hT hb.le)
      calc (√b * x) ^ 2 = b * (x * x) := by rw [mul_pow, Real.sq_sqrt hb.le]; ring
        _ ≤ b * ((T / b) * K) := mul_le_mul_of_nonneg_left this hb.le
        _ = T * K := by field_simp
    have := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (mul_nonneg hsb.le hx0)] at this
    linarith [Real.sqrt_nonneg b]
  · push Not at hxT
    -- x − 1 ≤ T/b < x, and x − 1 ≤ K
    have hy0 : 0 ≤ T / b := div_nonneg hT hb.le
    have h1 : (√b * (T / b)) ^ 2 ≤ T * K := by
      have hTK : T / b ≤ K := by linarith
      have : (T / b) * (T / b) ≤ (T / b) * K := mul_le_mul_of_nonneg_left hTK hy0
      calc (√b * (T / b)) ^ 2 = b * ((T / b) * (T / b)) := by rw [mul_pow, Real.sq_sqrt hb.le]; ring
        _ ≤ b * ((T / b) * K) := mul_le_mul_of_nonneg_left this hb.le
        _ = T * K := by field_simp
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (mul_nonneg hsb.le hy0)] at h2
    have : √b * x ≤ √b * (T / b) + √b := by nlinarith
    linarith

/-- **`walkW` by counts.** If every count is in `[0, min(T/Bt j + 1, K)]`, epochs are positive and nonincreasing,
then `walkW A B Bt D ρ nb ≤ D·max(ρ,1)·(A·K + B·(√(T·K) + √(Bt 0)))`. -/
theorem walkW_le_count {A B ρ K T : ℝ} {Bt : ℕ → ℕ} {D : ℕ} (hD : 1 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hpos : ∀ j, 0 < Bt j) (hanti : ∀ i j, i ≤ j → j < D → Bt j ≤ Bt i) (nb : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ nb j) (hN : ∀ j, nb j ≤ T / Bt j + 1) (hKj : ∀ j, nb j ≤ K) :
    Pool.P0250.walkW A B Bt D ρ nb ≤ D * max ρ 1 * (A * K + B * (√(T * K) + √(Bt 0 : ℝ))) := by
  set M := max ρ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMρ : ρ ≤ M := le_max_left _ _
  set Q := A * K + B * (√(T * K) + √(Bt 0 : ℝ))
  -- one thread term
  have hterm : ∀ j, 1 ≤ j → j < D → (A + B * √(Bt j : ℝ)) * nb (j - 1) ≤ Q := by
    intro j hj hjD
    have hb : (0 : ℝ) < Bt j := by exact_mod_cast hpos j
    have hle : (Bt j : ℝ) ≤ Bt (j - 1) := by exact_mod_cast hanti (j - 1) j (Nat.sub_le j 1) hjD
    have hx1 : nb (j - 1) ≤ T / Bt j + 1 := by
      have := hN (j - 1)
      have : T / (Bt (j - 1) : ℝ) ≤ T / Bt j := div_le_div_of_nonneg_left hT hb hle
      linarith
    have hs := sqrt_mul_min_le hb hT hK (h0 _) hx1 (hKj _)
    have hsj : √(Bt j : ℝ) ≤ √(Bt 0 : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hanti 0 j (Nat.zero_le j) hjD)
    have : A * nb (j - 1) ≤ A * K := mul_le_mul_of_nonneg_left (hKj _) hA
    nlinarith [mul_le_mul_of_nonneg_left hs hB, mul_le_mul_of_nonneg_left hsj hB]
  have hQ : 0 ≤ Q := by positivity
  unfold Pool.P0250.walkW Pool.P0250.ccP
  have hsum : ∑ j ∈ Ico 1 D, ρ * (A + B * √(Bt j : ℝ)) * nb (j - 1) ≤ ∑ _j ∈ Ico 1 D, M * Q :=
    Finset.sum_le_sum fun j hj => by
      simp only [Finset.mem_Ico] at hj
      have h := hterm j hj.1 hj.2
      have hnn : 0 ≤ (A + B * √(Bt j : ℝ)) * nb (j - 1) := mul_nonneg (by positivity) (h0 _)
      calc ρ * (A + B * √(Bt j : ℝ)) * nb (j - 1) = ρ * ((A + B * √(Bt j : ℝ)) * nb (j - 1)) := by ring
        _ ≤ M * Q := mul_le_mul hMρ h hnn (by linarith)
  have hlast : (A + B * √(Bt (D - 1) : ℝ)) * nb (D - 1) ≤ M * Q := by
    have hb : (0 : ℝ) < Bt (D - 1) := by exact_mod_cast hpos _
    have hs := sqrt_mul_min_le hb hT hK (h0 _) (hN _) (hKj _)
    have hsj : √(Bt (D - 1) : ℝ) ≤ √(Bt 0 : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hanti 0 (D - 1) (Nat.zero_le _) (by omega))
    have : A * nb (D - 1) ≤ A * K := mul_le_mul_of_nonneg_left (hKj _) hA
    have : (A + B * √(Bt (D - 1) : ℝ)) * nb (D - 1) ≤ Q := by
      nlinarith [mul_le_mul_of_nonneg_left hs hB, mul_le_mul_of_nonneg_left hsj hB]
    nlinarith
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hc : ((D - 1 : ℕ) : ℝ) = D - 1 := by rw [Nat.cast_sub hD]; simp
  rw [hc] at hsum
  nlinarith

/-- `walkW` is linear in the counts: `Σ_ω w ω · walkW(nb ω) = walkW(Σ_ω w ω · nb ω)`. -/
theorem walkW_expect {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A B ρ : ℝ) (Bt : ℕ → ℕ) (D : ℕ) (nb : Ω → ℕ → ℝ) :
    ∑ ω, w ω * Pool.P0250.walkW A B Bt D ρ (nb ω) =
      Pool.P0250.walkW A B Bt D ρ (fun j => ∑ ω, w ω * nb ω j) := by
  unfold Pool.P0250.walkW
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => by ring
  · exact Finset.sum_congr rfl fun ω _ => by ring

/-- **Expected walk weight from the expected TOTAL bad count.** For weights `w ≥ 0` summing to `1`, pathwise counts
`0 ≤ nb ω j ≤ T/Bt j + 1` and `Kb = E[Σ_{k<D} nb_k]`:
`E[walkW(nb)] ≤ D·max(ρ,1)·(A·Kb + B·(√(T·Kb) + √(Bt 0)))`. -/
theorem exp_walkW_le {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    {A B ρ T : ℝ} {Bt : ℕ → ℕ} {D : ℕ} (hD : 1 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hT : 0 ≤ T)
    (hpos : ∀ j, 0 < Bt j) (hanti : ∀ i j, i ≤ j → j < D → Bt j ≤ Bt i) (nb : Ω → ℕ → ℝ) (h0 : ∀ ω j, 0 ≤ nb ω j)
    (hN : ∀ ω j, nb ω j ≤ T / Bt j + 1) :
    ∑ ω, w ω * Pool.P0250.walkW A B Bt D ρ (nb ω) ≤
      D * max ρ 1 * (A * (∑ ω, w ω * ∑ k ∈ range D, nb ω k)
        + B * (√(T * ∑ ω, w ω * ∑ k ∈ range D, nb ω k) + √(Bt 0 : ℝ))) := by
  rw [walkW_expect]
  set K := ∑ ω, w ω * ∑ k ∈ range D, nb ω k
  have hK : 0 ≤ K := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hw0 ω) (Finset.sum_nonneg fun k _ => h0 ω k)
  -- E nb_j ≤ K for j < D; for j ≥ D the count is not used by walkW, so cap it
  set nb' : ℕ → ℝ := fun j => if j < D then ∑ ω, w ω * nb ω j else 0
  have heq : Pool.P0250.walkW A B Bt D ρ (fun j => ∑ ω, w ω * nb ω j) = Pool.P0250.walkW A B Bt D ρ nb' := by
    unfold Pool.P0250.walkW
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by
        simp only [Finset.mem_Ico] at hj
        simp only [nb', show j - 1 < D by omega, if_true]
    · simp only [nb', show D - 1 < D by omega, if_true]
  rw [heq]
  refine walkW_le_count hD hA hB hρ hK hT hpos hanti nb' (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · simp only [nb']; split_ifs
    · exact Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (h0 ω j)
    · exact le_rfl
  · simp only [nb']; split_ifs
    · calc ∑ ω, w ω * nb ω j ≤ ∑ ω, w ω * (T / Bt j + 1) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hN ω j) (hw0 ω)
        _ = T / Bt j + 1 := by rw [← Finset.sum_mul, hw1, one_mul]
    · have : (0 : ℝ) < Bt j := by exact_mod_cast hpos j
      positivity
  · simp only [nb']; split_ifs with hj
    · exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _ => h0 ω k) (Finset.mem_range.2 hj)) (hw0 ω)
    · exact hK

section P0250

open Pool.P0194 Pool.P0001 Pool.P0250 Pool.P0089 Pool.P0050 Pool.P0212 Pool.P0231 Pool.P0242

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ) (ρG : AState ι → Finset ι → Option ι → Bool → ℝ) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin (Pool.P0225.withAlgG P η L N G γ wE ρG).K → ι → Bool) (T : ℕ)
  (rc0 : RC (Pool.P0225.withAlgG P η L N G γ wE ρG))

local notation "QQ" => Pool.P0225.withAlgG P η L N G γ wE ρG

/-- **P0250's `E[walkW(nBad)]` from the expected TOTAL bad count.** For P0250's `alg_expect_final` term, with
`Kb = E[Σ_{k<D} nBad_k]` over the `T` round coins:
`E[walkW(A, B, nBad)] ≤ D·max(ρ,1)·(A·Kb + B·(√(T·Kb) + √(Bt 0)))`. -/
theorem exp_walkW_nbad (hL : (QQ).IsLaw) (hN : 0 < (QQ).N) (hBt : Pool.P0065.BtHyp (QQ).D (QQ).Bt)
    {A B ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (cstar : ℕ → ℕ → ι) :
    ∑ ω : Fin T → RC (QQ), Pool.P0202.pw (wR (QQ)) ω *
        walkW A B (QQ).Bt (QQ).D ρ (fun j => nbad P η L N G γ wE ρG ℓ (Pool.P0210.extR (QQ) rc0 ω) ωs φ T cstar j) ≤
      (QQ).D * max ρ 1 * (A * (∑ ω : Fin T → RC (QQ), Pool.P0202.pw (wR (QQ)) ω *
          ∑ k ∈ range (QQ).D, nbad P η L N G γ wE ρG ℓ (Pool.P0210.extR (QQ) rc0 ω) ωs φ T cstar k)
        + B * (√(T * ∑ ω : Fin T → RC (QQ), Pool.P0202.pw (wR (QQ)) ω *
            ∑ k ∈ range (QQ).D, nbad P η L N G γ wE ρG ℓ (Pool.P0210.extR (QQ) rc0 ω) ωs φ T cstar k)
          + √((QQ).Bt 0 : ℝ))) :=
  exp_walkW_le _ (fun ω => Pool.P0228.pw_nonneg (QQ) hL ω) (Pool.P0228.sum_pw (QQ) hL hN T) hBt.hD hA hB hρ
    (Nat.cast_nonneg T) hBt.pos
    (fun i j hij hj => Nat.le_of_dvd (hBt.pos i) (hBt.dvd_of_le hij hj)) _
    (fun ω j => by unfold nbad; exact Nat.cast_nonneg _)
    (fun ω j => by unfold nbad; exact nBadB_le_real _ _ _ _ (hBt.pos j))

end P0250

end Pool.P0267
