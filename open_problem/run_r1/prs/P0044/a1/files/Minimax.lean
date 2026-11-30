import Pool.P0044.Bridge
import Pool.P0010.Reductions

open Real Finset
open Pool.P0001
open scoped Pool.P0001

namespace Pool.P0044

open Pool.P0035

variable {n : ℕ}

/-- Loss probabilities: all arms `1/2`, except arm `j` with `1/2 - ε`. -/
noncomputable def qj (ε : ℝ) (j : Fin n) (a : Fin n) : ℝ := if a = j then 1 / 2 - ε else 1 / 2

/-- Reference environment: every arm has loss probability `1/2`. -/
noncomputable def q0 : Fin n → ℝ := fun _ => 1 / 2

lemma sqrt_le_amgm {y a : ℝ} (hy : 0 ≤ y) (ha : 0 < a) : Real.sqrt y ≤ (y / a + a) / 2 := by
  have h := sq_nonneg (Real.sqrt y - a)
  have hs := Real.sq_sqrt hy
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have : Real.sqrt y * 2 * a ≤ y + a ^ 2 := by nlinarith
  calc Real.sqrt y * 2 = (Real.sqrt y * 2 * a) / a := by field_simp
    _ ≤ (y + a ^ 2) / a := div_le_div_of_nonneg_right this ha.le
    _ = y / a + a := by field_simp

/-- Average over the hidden good arm `j` of its expected number of pulls is small. -/
lemma avg_pulls_le (M : Machine n) (T : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε)
    (hε2 : 4 * ε ^ 2 ≤ 1 / 2) (hεlt : ε < 1 / 2) :
    (∑ j, pulls M (qj ε j) j T) / n ≤ T / n + T * Real.sqrt (8 * ε ^ 2 * T / n) := by
  have hq0a : ∀ a : Fin n, 0 ≤ q0 a := fun _ => by norm_num [q0]
  have hq0b : ∀ a : Fin n, q0 a ≤ 1 := fun _ => by norm_num [q0]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkl : klv (bern (1 / 2)) (bern (1 / 2 - ε)) ≤ 4 * ε ^ 2 := klv_bern_half_le ε hε hε2
  -- per-arm comparison
  have hper : ∀ j : Fin n, pulls M (qj ε j) j T ≤ pulls M q0 j T +
      T * Real.sqrt (8 * ε ^ 2 * pulls M q0 j T) := by
    intro j
    have h := pulls_le (M := M) (q := q0) (q' := qj ε j) hq0a hq0b
      (fun a => by unfold qj; split_ifs <;> linarith) (fun a => by unfold qj; split_ifs <;> linarith)
      j (fun a ha => by simp [qj, q0, ha]) T
    have hkl' : klv (bern (q0 j)) (bern (qj ε j j)) ≤ 4 * ε ^ 2 := by
      simpa [q0, qj] using hkl
    have hp0 := pulls_nonneg (M := M) hq0a hq0b j T
    have hk0 : 0 ≤ klv (bern (q0 j)) (bern (qj ε j j)) := by
      have e1 : q0 j = 1 / 2 := rfl
      have e2 : qj ε j j = 1 / 2 - ε := by simp [qj]
      rw [e1, e2]
      exact klv_nonneg _ _ (bern_nonneg (by norm_num) (by norm_num))
        (bern_nonneg (by linarith) (by linarith))
        (fun b h => absurd h (bern_pos (by linarith) (by linarith) b).ne') (sum_bern _) (sum_bern _)
    refine h.trans ?_
    have hin : 2 * (pulls M q0 j T * klv (bern (q0 j)) (bern (qj ε j j))) ≤
        8 * ε ^ 2 * pulls M q0 j T := by nlinarith
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hin) (Nat.cast_nonneg T : (0:ℝ) ≤ T)
    linarith
  have hsum0 : ∑ j, pulls M q0 j T = T := sum_pulls hq0a hq0b T
  -- Cauchy–Schwarz via AM–GM with the parameter a = √(8 ε² T / n)
  by_cases hε0 : ε = 0
  · subst hε0
    have : ∀ j : Fin n, pulls M (qj 0 j) j T ≤ pulls M q0 j T := by
      intro j; have := hper j; simpa using this
    have hs : ∑ j, pulls M (qj 0 j) j T ≤ T := (Finset.sum_le_sum fun j _ => this j).trans hsum0.le
    have : (∑ j, pulls M (qj 0 j) j T) / n ≤ T / n := div_le_div_of_nonneg_right hs hnr.le
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      zero_div, Real.sqrt_zero, add_zero]
    exact this
  have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  by_cases hT0 : T = 0
  · subst hT0; simp [pulls]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT0
  set a := Real.sqrt (8 * ε ^ 2 * T / n) with ha
  have hapos : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hsq : ∀ j : Fin n, Real.sqrt (8 * ε ^ 2 * pulls M q0 j T) ≤
      (8 * ε ^ 2 * pulls M q0 j T / a + a) / 2 := fun j =>
    sqrt_le_amgm (mul_nonneg (by positivity) (pulls_nonneg (M := M) hq0a hq0b j T)) hapos
  have hsum : ∑ j, Real.sqrt (8 * ε ^ 2 * pulls M q0 j T) ≤ n * a := by
    calc ∑ j, Real.sqrt (8 * ε ^ 2 * pulls M q0 j T)
        ≤ ∑ j, (8 * ε ^ 2 * pulls M q0 j T / a + a) / 2 := Finset.sum_le_sum fun j _ => hsq j
      _ = (8 * ε ^ 2 * T / a + n * a) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum0]
          simp
      _ = n * a := by
          have ha2 : a ^ 2 = 8 * ε ^ 2 * T / n := Real.sq_sqrt (by positivity)
          have ha3 : a ^ 2 * n = 8 * ε ^ 2 * T := by rw [ha2]; field_simp
          field_simp
          linarith [ha3]
  calc (∑ j, pulls M (qj ε j) j T) / n
      ≤ (∑ j, (pulls M q0 j T + T * Real.sqrt (8 * ε ^ 2 * pulls M q0 j T))) / n :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hper j) hnr.le
    _ = T / n + T * (∑ j, Real.sqrt (8 * ε ^ 2 * pulls M q0 j T)) / n := by
        rw [Finset.sum_add_distrib, hsum0, ← Finset.mul_sum, add_div]
    _ ≤ T / n + T * (n * a) / n := by
        gcongr
    _ = T / n + T * a := by field_simp

lemma qj_mem (ε : ℝ) (hε : 0 ≤ ε) (hεlt : ε < 1 / 2) (j a : Fin n) :
    0 < qj ε j a ∧ qj ε j a < 1 := by
  unfold qj; split_ifs <;> constructor <;> linarith

lemma wt_nonneg (q : Fin n → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) {m : ℕ}
    (ω : Fin m → Fin n → Bool) : 0 ≤ wt q ω :=
  Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun i _ => bern_nonneg (hq0 i) (hq1 i) _

/-- Averaged regret against the environment with good arm `j`. -/
lemma avg_regret_ge (M : Machine n) (T : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hεlt : ε < 1 / 2) (j : Fin n) :
    ε * (T - pulls M (qj ε j) j T) ≤
      ∑ ω : Fin T → Fin n → Bool, wt (qj ε j) ω * regret M (ext ω) T := by
  have hq0 : ∀ a, 0 ≤ qj ε j a := fun a => (qj_mem ε hε hεlt j a).1.le
  have hq1 : ∀ a, qj ε j a ≤ 1 := fun a => (qj_mem ε hε hεlt j a).2.le
  have hlow : ∀ ω : Fin T → Fin n → Bool,
      wt (qj ε j) ω * (∑ t ∈ Finset.range T, M.expLoss (ext ω) t - cumLoss (ext ω) T j) ≤
      wt (qj ε j) ω * regret M (ext ω) T := by
    intro ω
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg _ hq0 hq1 ω)
    have := bestLoss_le_cumLoss (ext ω) T j
    unfold regret; linarith
  refine le_trans ?_ (Finset.sum_le_sum fun ω _ => hlow ω)
  simp_rw [mul_sub, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, avg_cumLoss]
  rw [Finset.sum_congr rfl fun t ht => avg_expLoss M (qj ε j) T t (Finset.mem_range.1 ht)]
  have hrow : ∀ t x, ∑ a, (M.act t x a).toReal * qj ε j a =
      1 / 2 - ε * (M.act t x j).toReal := by
    intro t x
    have h1 : ∀ a, (M.act t x a).toReal * qj ε j a =
        (M.act t x a).toReal * (1 / 2) - (if a = j then ε * (M.act t x j).toReal else 0) := by
      intro a; unfold qj; split_ifs with h <;> [rw [h]; skip] <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, pmf_sum_toReal, Finset.sum_ite_eq']
    simp
  have hq0' : ∀ a, 0 ≤ qj ε j a := hq0
  simp_rw [hrow, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    envState_sum hq0 hq1]
  have hp : ∑ t ∈ Finset.range T, ∑ x, envState M (qj ε j) t x * (ε * (M.act t x j).toReal) =
      ε * pulls M (qj ε j) j T := by
    unfold pulls
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hp]
  simp [qj]
  ring_nf
  linarith

/-- **Minimax lower bound** (no memory restriction): for `2 ≤ n ≤ T`, every machine on `n` arms
has expected regret at least `√(n T) / 64` on some oblivious loss sequence. -/
theorem exists_regret_ge (n T : ℕ) (hn : 2 ≤ n) (hnT : n ≤ T) (M : Machine n) :
    ∃ ℓ : LossSeq n, Real.sqrt (n * T) / 64 ≤ regret M ℓ T := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hT : (n : ℝ) ≤ T := by exact_mod_cast hnT
  have hT0 : (0 : ℝ) < T := by linarith
  set ε := Real.sqrt (n / T) / 8 with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hεsq : ε ^ 2 = n / T / 64 := by
    rw [hεdef, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hnT1 : (n : ℝ) / T ≤ 1 := by rw [div_le_one hT0]; exact hT
  have hε2 : 4 * ε ^ 2 ≤ 1 / 2 := by rw [hεsq]; nlinarith
  have hεlt : ε < 1 / 2 := by nlinarith
  -- `8 ε T = √(n T)`
  have hεT : ε * T * 8 = Real.sqrt (n * T) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have : (ε * T * 8) * (ε * T * 8) = 64 * ε ^ 2 * T ^ 2 := by ring
    rw [this, hεsq]; field_simp
  -- average over the good arm and the losses
  let ι := Fin n × (Fin T → Fin n → Bool)
  let w : ι → ℝ := fun p => wt (qj ε p.1) p.2 / n
  have hw0 : ∀ p : ι, 0 ≤ w p := fun p =>
    div_nonneg (wt_nonneg _ (fun a => (qj_mem ε hε0 hεlt p.1 a).1.le)
      (fun a => (qj_mem ε hε0 hεlt p.1 a).2.le) _) hn0.le
  have hw1 : ∑ p : ι, w p = 1 := by
    simp only [w, ι, Fintype.sum_prod_type, ← Finset.sum_div, sum_wt]
    simp [hn0.ne']
  have havg := avg_pulls_le M T (by omega) ε hε0 hε2 hεlt
  have h8 : 8 * ε ^ 2 * T / n = 1 / 8 := by rw [hεsq]; field_simp; ring
  rw [h8] at havg
  have hsq8 : Real.sqrt (1 / 8) ≤ 9 / 25 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hTn : (T : ℝ) / n ≤ T / 2 := div_le_div_of_nonneg_left hT0.le (by norm_num) hnr
  have hmain : Real.sqrt (n * T) / 64 ≤ ∑ p : ι, w p * regret M (ext p.2) T := by
    simp only [w, ι, Fintype.sum_prod_type]
    have : ∀ j : Fin n, ∑ ω : Fin T → Fin n → Bool, wt (qj ε j) ω / n * regret M (ext ω) T =
        (∑ ω : Fin T → Fin n → Bool, wt (qj ε j) ω * regret M (ext ω) T) / n := by
      intro j; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ω _ => by ring
    simp_rw [this, ← Finset.sum_div]
    have hlow : ∑ j, ε * (T - pulls M (qj ε j) j T) ≤
        ∑ j, ∑ ω : Fin T → Fin n → Bool, wt (qj ε j) ω * regret M (ext ω) T :=
      Finset.sum_le_sum fun j _ => avg_regret_ge M T ε hε0 hεlt j
    have hsumj : ∑ j, ε * (T - pulls M (qj ε j) j T) =
        ε * (n * T - ∑ j, pulls M (qj ε j) j T) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
    rw [hsumj] at hlow
    rw [le_div_iff₀ hn0]
    have hpl : ∑ j, pulls M (qj ε j) j T ≤ n * (T / n + T * Real.sqrt (1 / 8)) := by
      have := havg; rw [div_le_iff₀ hn0] at this; linarith
    have : Real.sqrt (n * T) / 64 * n ≤ ε * (n * T - ∑ j, pulls M (qj ε j) j T) := by
      rw [← hεT]
      have hTa : n * (T / n + T * Real.sqrt (1 / 8)) ≤ n * (T / 2 + T * (9 / 25)) := by
        apply mul_le_mul_of_nonneg_left _ hn0.le
        nlinarith
      have hnT0 : 0 ≤ (n : ℝ) * T := by positivity
      have hdiff : (n : ℝ) * T / 8 ≤ n * T - ∑ j, pulls M (qj ε j) j T := by
        have := hpl.trans hTa
        nlinarith
      have := mul_le_mul_of_nonneg_left hdiff hε0
      calc ε * ↑T * 8 / 64 * ↑n = ε * (n * T / 8) := by ring
        _ ≤ _ := this
    linarith
  obtain ⟨p, -, hp⟩ := Pool.P0010.exists_regret_ge_of_average w hw0 hw1 (fun p => ext p.2) M T _
    hmain
  exact ⟨ext p.2, hp⟩

/-- Any regret guarantee of a family (in the sense of `Pool.P0001.RegretBound`) is at least
`√(n T) / 64` whenever `2 ≤ n ≤ T`, whatever the memory. -/
theorem regretBound_ge {F : Family} {R : ℕ → ℕ → ℝ} (hR : RegretBound F R) (n T : ℕ)
    (hn : 2 ≤ n) (hnT : n ≤ T) : Real.sqrt (n * T) / 64 ≤ R n T := by
  obtain ⟨ℓ, hℓ⟩ := exists_regret_ge n T hn hnT (F n T (by omega))
  exact hℓ.trans (hR n T (by omega) hnT ℓ)

end Pool.P0044
