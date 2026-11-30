-- evidence: other unitEnd_valid_iff
import Pool.P0104.Basic

open Pool.P0104

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (p : Prm n ι)

theorem unitEnd_valid_iff (x : Raw p) (a : ℕ) (β : ι → ℕ) (z : Jd p → Bool) :
    Pool.P0078.Valid p.Ns (unitEnd p x a β z) ↔ (Pool.P0078.U (unitEnd p x a β z)).card ≤ p.Ns := by
  classical
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · intro c d hcd
    rw [unitEnd_table]
    have : ¬ (c ∈ Finset.univ.biUnion (unitEnd p x a β z).1 ∧ d ∈ Finset.univ.biUnion (unitEnd p x a β z).1 ∧
        c ∈ Pool.P0078.U x ∧ d ∈ Pool.P0078.U x) := by
      rintro ⟨h1, h2, -, -⟩; rcases hcd with h | h
      · exact h h1
      · exact h h2
    split_ifs <;> rfl
  · intro c hc
    have hc' : c ∉ Finset.univ.biUnion (unitEnd p x a β z).1 := hc
    rw [unitEnd_hedge]
    split_ifs <;> rfl

/-- The Hedge reset rule, decoded: on a present copy each level continues iff the copy was present
before and the level's dyadic block does not end at `a + 1`. -/
theorem decH_unitEnd (x : Raw p) (a : ℕ) (β : ι → ℕ) (z : Jd p → Bool) (c : ι)
    (hc : c ∈ Pool.P0078.U (unitEnd p x a β z)) (l : Fin (p.L + 1)) :
    decH p ((unitEnd p x a β z).2.2 c) l =
      if c ∈ Pool.P0078.U x ∧ ¬ 2 ^ (l : ℕ) ∣ a + 1 then
        (capF p.NN (hN p x c l + β c), capF p.MM ((hM p x c l + kM p x β).toNat)) else (0, 0) := by
  classical
  have hc' : c ∈ Finset.univ.biUnion (unitEnd p x a β z).1 := hc
  rw [unitEnd_hedge]
  simp only [hc', if_true, decH_encH]

/-- `kM ≥ 0` when `η ≥ 0`, `δ > 0`: the `toNat` truncation never fires in the intended regime. -/
theorem kM_nonneg (hη : 0 ≤ p.η) (hδ : 0 < p.δ) (x : Raw p) (β : ι → ℕ) : 0 ≤ kM p x β := by
  unfold kM
  have hden_le : ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c) ≤ totW p x := by
    unfold totW
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun l _ => ?_
    have h1 : Real.exp (-p.η * β c) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ β c := Nat.cast_nonneg _; nlinarith
    have h0 : 0 ≤ wM p x c l := (Real.exp_pos _).le
    nlinarith
  have hden_nn : 0 ≤ ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hlog : 0 ≤ Real.log (totW p x / ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c)) := by
    rcases hden_nn.eq_or_lt with h | h
    · rw [← h, div_zero, Real.log_zero]
    · exact Real.log_nonneg ((one_le_div h).2 hden_le)
  have : (0:ℝ) ≤ Real.log (totW p x / ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c)) / p.δ :=
    div_nonneg hlog hδ.le
  rw [round_eq]
  exact Int.floor_nonneg.mpr (by linarith)
