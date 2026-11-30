import Pool.P0294.Statement

/-!
# audit3: the EXPLICIT family behind `Pool.P0294.main`

`Pool.P0294.main` obtains its machines with `Classical.choose` (P0173's `minimax_of_StepAtIn`) from an existence
statement whose levels are themselves only asserted to exist (`StepAtIn`, `FamHyp`). This file writes the algorithm
down as definitions and re-proves P0001's three properties for it:

* `stepE n hn H A`: P0284's one-level machine `machF n H q A` at P0161's rate `q = qOf cE kE n H`, with the constants
  of the final proof (`Cg = 10¹⁷·5³⁰`, `kg = 30`, `cE = max (CF Cg) 0 + 6`, `kE = max 28 30`).
* `algR c k n hn step H`: the horizon recursion (well-founded on `H`): the trivial coin algorithm (always arm `0`)
  when `H = 0` or `H ≤ (12 Λ²)² n`, else `step H (algR … ⌈4 q H⌉)` (the `min … (H - 1)` only makes termination
  syntactic; it is inactive in the recursive case, `hnext`).
* `famE n T hn`: `(algR cE kE n hn (stepE n hn) T).toMachine` for `2 ≤ n ≤ T`, P0161's trivial machine otherwise.
* `famE_spec`: `famE` is homogeneous, has P0001's `MemoryBound` and the `Õ(√(nT))` `RegretBound`.

The proofs are the pool's own (P0292's `famHyp_of_good`, P0278's `stepAtIn_of_famHypAt`, P0173's `exists_machineIn`
and `minimax_of_StepAtIn`), copied with the witness fixed instead of existentially quantified.
-/

namespace Audit3E

open Pool.P0001

/-- `Cg` of `Pool.P0294.goodBound`. -/
noncomputable def Cg0 : ℝ := 100000000000000000 * 5 ^ 30
/-- The step constants of the final proof: `c = max (CF Cg) 0 + 6`, `k = max 28 30`. -/
noncomputable def cE : ℝ := max (Pool.P0292.CF Cg0) 0 + 6
def kE : ℕ := max 28 30

/-- P0278's `FamHyp C k` with the witness fixed to P0284's `machF`. -/
def FamHypE (C : ℝ) (k : ℕ) : Prop :=
  ∀ (n T : ℕ) [NeZero n] (q : ℝ), 1 ≤ n → n ≤ T → (n : ℝ) / T ≤ q → q ≤ 1 / 32 →
    ∀ A : Pool.P0050.CoinAlg n, Pool.P0173.CoinHom A →
      Pool.P0173.CoinHom (Pool.P0284.machF n T q A) ∧
      (Pool.P0284.machF n T q A).toMachine.memBits ≤ A.toMachine.memBits + C * Pool.P0161.Lg n T ^ k ∧
        ∃ (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (β : ℝ) (Tb : ℕ), 0 < γ ∧ γ * Tb ≤ q * T ∧ Tb ≤ 2 * T ∧
          0 ≤ β ∧ β ≤ 2 * γ ∧
          ∀ ℓ : LossSeq n, ∃ ℓ' : LossSeq n,
            regret (Pool.P0284.machF n T q A).toMachine ℓ T ≤
              C * Pool.P0161.Lg n T ^ k * Real.sqrt (n * T / q) +
                β * regret (Pool.P0055.Sub A.toMachine γ h0 h1) ℓ' Tb

section Fam

open Finset Pool.P0261 Pool.P0284 Pool.P0194 Pool.P0290 Pool.P0292
open scoped Pool.P0290 Pool.P0201 Pool.P0287 Pool.P0050
open Classical

set_option maxHeartbeats 8000000 in
/-- P0292's `famHyp_of_good` with the witness `machF n T q A` fixed (same proof). -/
theorem famHypE {Cg : ℝ} {kg : ℕ} (hG : GoodBound Cg kg) : FamHypE (CF Cg) (max 28 kg) := by
  intro n T _ q hn hnT hnq hq1 A hA
  have hT1 : 1 ≤ T := le_trans hn hnT
  have hTr : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < q := lt_of_lt_of_le (div_pos hn0 hTr) hnq
  have hLg := Pool.P0161.one_le_Lg hn hT1
  set k := max 28 kg with hk
  have hLk : ∀ a, a ≤ k → Pool.P0161.Lg n T ^ a ≤ Pool.P0161.Lg n T ^ k := fun a ha => pow_le_pow_right₀ hLg ha
  have hLk1 : 1 ≤ Pool.P0161.Lg n T ^ k := one_le_pow₀ hLg
  have hCF : CF Cg = 6 + 5000000000000000 * 5 ^ 28 + max Cg 0 + 160 * 600001 ^ 2 * 5 ^ 26 := rfl
  refine ⟨machF_hom n T q A, ?_, q / 2, by positivity, by linarith, ?_⟩
  · -- memory
    refine (memBits_machF_Lg n T q A hn hnT hq hq1 hnq).trans (add_le_add le_rfl ?_)
    have h26 := hLk 26 (by omega)
    have : 160 * 600001 ^ 2 * 5 ^ 26 ≤ CF Cg := by rw [hCF]; have := le_max_right Cg 0; norm_num; linarith
    have hC0 : 0 ≤ CF Cg := by rw [hCF]; have := le_max_right Cg 0; positivity
    exact mul_le_mul this h26 (by positivity) hC0
  · -- the regret
    have hK := KcF_pos n T q hq
    have hsw := slot_weights_le n T q hq
    have hX1 : (∑ s : Σ j : Fin (famM n T q A).P.D, Fin ((famM n T q A).P.sl j), (famM n T q A).P.xr s.1) ≤ q / 4 := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hsw.1
    have hκ : (∑ j : Fin (famM n T q A).P.D, ((famM n T q A).P.sl j : ℝ)) *
        ∑ j : Fin (famM n T q A).P.D, (famM n T q A).P.xr j ≤ q / 4 := hsw.2
    have hκ0 : 0 ≤ (∑ j : Fin (famM n T q A).P.D, ((famM n T q A).P.sl j : ℝ)) *
        ∑ j : Fin (famM n T q A).P.D, (famM n T q A).P.xr j :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => (xr_pos hK j).le)
    have hX10 : 0 ≤ (∑ s : Σ j : Fin (famM n T q A).P.D, Fin ((famM n T q A).P.sl j), (famM n T q A).P.xr s.1) :=
      Finset.sum_nonneg fun s _ => (xr_pos hK s.1).le
    have hwB : (famM n T q A).P.wB = q / 2 := rfl
    refine ⟨(famM n T q A).P.wB + ∑ s : Σ j : Fin (famM n T q A).P.D, Fin ((famM n T q A).P.sl j),
        (famM n T q A).P.xr s.1 + (∑ j : Fin (famM n T q A).P.D, ((famM n T q A).P.sl j : ℝ)) *
          ∑ j : Fin (famM n T q A).P.D, (famM n T q A).P.xr j, Tp T, by positivity, ?_, Tp_le T hT1,
        by rw [hwB]; positivity, by rw [hwB]; linarith, fun ℓ => ?_⟩
    · have : (Tp T : ℝ) ≤ 2 * T := by exact_mod_cast Tp_le T hT1
      nlinarith
    · refine ⟨Pool.P0206.sh (Pool.P0140.zeroAfter ℓ T), ?_⟩
      -- coins to start from
      have hNA : 0 < (famM n T q A).P.N := NeZero.pos _
      let y : A.Y := A.μ.support_nonempty.some
      let z : A.Z := A.ν.support_nonempty.some
      let rc₀ : RC (famM n T q A).P := (none, ⟨0, hNA⟩, y, z)
      let ω₀ : Pool.P0201.Yc (famM n T q A) × Pool.P0201.Zc (famM n T q A) :=
        ((none, ⟨0, hNA⟩, y), (z, fun _ => false))
      have hle : T ≤ Tp T + 1 := (le_Tp T).trans (Nat.le_succ _)
      rw [← Pool.P0140.regret_zeroAfter (machF n T q A).toMachine ℓ hle]
      have hR := regret_famM_le n T q A hn hnT hq hq1 hnq (Pool.P0140.zeroAfter ℓ T) ω₀ rc₀
      have hgood := hG n T q A hA hn hnT hq hq1 hnq (Pool.P0140.zeroAfter ℓ T) rc₀
      have eM : regret (machF n T q A).toMachine (Pool.P0140.zeroAfter ℓ T) (Tp T + 1) =
          regret (Pool.P0201.mach (famM n T q A)).toMachine (Pool.P0140.zeroAfter ℓ T) (Tp T + 1) := rfl
      rw [eM]
      refine hR.trans ?_
      set Q := Real.sqrt ((n : ℝ) * T / q) with hQ
      have hQ1 : 1 ≤ Q := Pool.P0291.Q_ge_one n T q hn hnT hq hq1 hnq
      have hΛ := Pool.P0284.BB_le_Lg n T hn hnT
      have hΛ0 : (0 : ℝ) ≤ Pool.P0291.Λ n T := by unfold Pool.P0291.Λ; positivity
      have hΛ28 : Pool.P0291.Λ n T ^ 28 ≤ 5 ^ 28 * Pool.P0161.Lg n T ^ k := by
        have h1 : Pool.P0291.Λ n T ^ 28 ≤ (5 * Pool.P0161.Lg n T) ^ 28 := pow_le_pow_left₀ hΛ0 hΛ 28
        rw [mul_pow] at h1
        have h2 := hLk 28 (le_max_left _ _)
        nlinarith
      have hQ0 : 0 ≤ Q := by linarith
      have k1 : 5000000000000000 * Pool.P0291.Λ n T ^ 28 * Pool.P0291.Q n T q ≤
          5000000000000000 * 5 ^ 28 * Pool.P0161.Lg n T ^ k * Q := by
        have := mul_le_mul_of_nonneg_right hΛ28 hQ0
        show 5000000000000000 * Pool.P0291.Λ n T ^ 28 * Q ≤ _
        nlinarith
      have k2 : Cg * Pool.P0161.Lg n T ^ kg * Q ≤ max Cg 0 * Pool.P0161.Lg n T ^ k * Q := by
        have hkg := hLk kg (le_max_right _ _)
        have h0 : 0 ≤ Pool.P0161.Lg n T ^ kg := by positivity
        have : Cg * Pool.P0161.Lg n T ^ kg ≤ max Cg 0 * Pool.P0161.Lg n T ^ k :=
          (mul_le_mul_of_nonneg_right (le_max_left Cg 0) h0).trans
            (mul_le_mul_of_nonneg_left hkg (le_max_right Cg 0))
        exact mul_le_mul_of_nonneg_right this hQ0
      have k3 : (6 : ℝ) ≤ 6 * Pool.P0161.Lg n T ^ k * Q := by nlinarith
      have k4 : 0 ≤ 160 * 600001 ^ 2 * 5 ^ 26 * Pool.P0161.Lg n T ^ k * Q := by positivity
      have eS : regret (Pool.P0055.Sub (famM n T q A).P.AB.toMachine (famM n T q A).P.wB (famM_isLaw n T q A hq hq1).1
          (Pool.P0202.wB_le_one _ (famM_isLaw n T q A hq hq1))) (Pool.P0206.sh (Pool.P0140.zeroAfter ℓ T)) (Tp T) =
          regret (Pool.P0055.Sub A.toMachine (q / 2) (by positivity) (by linarith))
            (Pool.P0206.sh (Pool.P0140.zeroAfter ℓ T)) (Tp T) := rfl
      rw [eS] at hR ⊢
      have eC : CF Cg * Pool.P0161.Lg n T ^ k * Q = (6 * Pool.P0161.Lg n T ^ k * Q) +
          5000000000000000 * 5 ^ 28 * Pool.P0161.Lg n T ^ k * Q + max Cg 0 * Pool.P0161.Lg n T ^ k * Q +
          160 * 600001 ^ 2 * 5 ^ 26 * Pool.P0161.Lg n T ^ k * Q := by rw [hCF]; ring
      rw [eC]
      linarith

end Fam

section Step

open Pool.P0050 Pool.P0055 Pool.P0161 Pool.P0173 Pool.P0278

/-- P0278's `stepAtIn_of_famHypAt` with the witness `machF` fixed (same proof). -/
theorem stepE_gen {C : ℝ} {k : ℕ} (hF : FamHypE C k) (n T : ℕ) [NeZero n] (hn : 1 ≤ n) (hnT : n ≤ T)
    (hq : (n : ℝ) / T ≤ qOf (max C 0 + 6) k n T) (A : CoinAlg n) (hA : CoinHom A) (RB : ℝ)
    (hRB : ∀ ℓ : LossSeq n, regret A.toMachine ℓ ⌈4 * qOf (max C 0 + 6) k n T * T⌉₊ ≤ RB) :
    CoinHom (Pool.P0284.machF n T (qOf (max C 0 + 6) k n T) A) ∧
      (Pool.P0284.machF n T (qOf (max C 0 + 6) k n T) A).toMachine.memBits ≤
        A.toMachine.memBits + (max C 0 + 6) * Lg n T ^ k ∧
      ∀ ℓ : LossSeq n, regret (Pool.P0284.machF n T (qOf (max C 0 + 6) k n T) A).toMachine ℓ T ≤
        (max C 0 + 6) * Lg n T ^ k * (Real.sqrt (n * T / qOf (max C 0 + 6) k n T) + RB) := by
  have hT : 1 ≤ T := le_trans hn hnT
  set c := max C 0 + 6 with hc
  set q := qOf c k n T with hqdef
  have hq0 : 0 < q := qOf_pos c k n T hn hT
  obtain ⟨hM, hmem, γ, h0, h1, β, Tb, hγ, hγT, hTb, hβ0, hβ, hreg⟩ :=
    hF n T q hn hnT hq (qOf_le c k n T hn hT) A hA
  have hL1 : 1 ≤ Lg n T := Pool.P0161.one_le_Lg hn hT
  have hLk : 1 ≤ Lg n T ^ k := one_le_pow₀ hL1
  have hCc : C ≤ c := by rw [hc]; linarith [le_max_left C 0]
  have hc6 : max C 0 + 4 ≤ c := by rw [hc]; linarith
  refine ⟨hM, ?_, fun ℓ => ?_⟩
  · refine hmem.trans ?_
    have : C * Lg n T ^ k ≤ c * Lg n T ^ k := mul_le_mul_of_nonneg_right hCc (by linarith)
    linarith
  · obtain ⟨ℓ', hℓ⟩ := hreg ℓ
    set H := ⌈4 * q * T⌉₊ with hH
    have hRB0 : 0 ≤ RB := by
      have := hRB (fun _ _ => false)
      rwa [Pool.P0144.regret_zero_seq] at this
    have hsub := Pool.P0067.regret_Sub_le_fixed A.toMachine (toMachine_isHomogeneous hA) hγ h1 ℓ' Tb H RB hRB0
      (fun ℓ'' m _ hmH => Pool.P0140.regret_prefix_le _ hRB ℓ'' hmH)
    have hHq : 4 * q * T ≤ H := Nat.le_ceil _
    have htail := Pool.P0067.tail_le_exp h0 Tb H (x := q * T) (by linarith)
    have hTb' : (Tb : ℝ) ≤ 2 * T := by exact_mod_cast hTb
    have hexp : (Tb : ℝ) * Real.exp (-(q * T)) ≤ 2 / q := by
      have := T_exp_le hq0 T
      have he := (Real.exp_pos (-(q * T))).le
      calc (Tb : ℝ) * Real.exp (-(q * T)) ≤ (2 * T) * Real.exp (-(q * T)) := mul_le_mul_of_nonneg_right hTb' he
        _ = 2 * (T * Real.exp (-(q * T))) := by ring
        _ ≤ 2 * (1 / q) := by linarith
        _ = 2 / q := by ring
    have hS : regret (Sub A.toMachine γ h0 h1) ℓ' Tb ≤ (1 / γ) * (RB + 2 / q) := by
      refine hsub.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : (Tb : ℝ) * ((1 + γ) ^ Tb / 2 ^ (H + 1)) ≤ Tb * Real.exp (-(q * T)) :=
        mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
      linarith
    have hβS : β * regret (Sub A.toMachine γ h0 h1) ℓ' Tb ≤ 2 * (RB + 2 / q) := by
      have hpos : 0 ≤ RB + 2 / q := by positivity
      calc β * regret (Sub A.toMachine γ h0 h1) ℓ' Tb ≤ β * ((1 / γ) * (RB + 2 / q)) :=
            mul_le_mul_of_nonneg_left hS hβ0
        _ = (β / γ) * (RB + 2 / q) := by ring
        _ ≤ 2 * (RB + 2 / q) := by
            apply mul_le_mul_of_nonneg_right _ hpos
            rw [div_le_iff₀ hγ]; linarith
    have hinv := inv_le_sqrt hn hT hq0 hq
    set s := Real.sqrt (n * T / q)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have h2q : 2 / q = 2 * (1 / q) := by ring
    -- assemble
    have hfin : C * Lg n T ^ k * s + 2 * (RB + 2 / q) ≤ c * Lg n T ^ k * (s + RB) := by
      have e1 : C * Lg n T ^ k * s ≤ max C 0 * Lg n T ^ k * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hs0
      have e2 : 4 * s ≤ 4 * Lg n T ^ k * s := by nlinarith
      have e3 : 2 * RB ≤ 6 * Lg n T ^ k * RB := by nlinarith
      have e4 : 0 ≤ max C 0 * Lg n T ^ k * RB :=
        mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) hRB0
      rw [hc, h2q]
      nlinarith
    linarith

/-- **The one-level step, written down**: P0284's `machF` at horizon `H` and rate `qOf cE kE n H`, on BASE `A`. -/
noncomputable def stepE (n : ℕ) (hn : 1 ≤ n) (H : ℕ) (A : CoinAlg n) : CoinAlg n :=
  @Pool.P0284.machF n H ⟨by omega⟩ (qOf cE kE n H) A

theorem stepE_spec (n : ℕ) (hn : 1 ≤ n) : ∀ T, n ≤ T → (n : ℝ) / T ≤ qOf cE kE n T →
    ∀ A : CoinAlg n, CoinHom A → ∀ RB : ℝ,
      (∀ ℓ : LossSeq n, regret A.toMachine ℓ ⌈4 * qOf cE kE n T * T⌉₊ ≤ RB) →
      CoinHom (stepE n hn T A) ∧
      (stepE n hn T A).toMachine.memBits ≤ A.toMachine.memBits + cE * Lg n T ^ kE ∧
      ∀ ℓ : LossSeq n, regret (stepE n hn T A).toMachine ℓ T ≤
        cE * Lg n T ^ kE * (Real.sqrt (n * T / qOf cE kE n T) + RB) := by
  intro T hnT hq A hA RB hRB
  haveI : NeZero n := ⟨by omega⟩
  exact stepE_gen (famHypE Pool.P0294.goodBound) n T hn hnT hq A hA RB hRB

end Step

section Rec

open Pool.P0050 Pool.P0161 Pool.P0173

/-- **The horizon recursion, written down.** -/
noncomputable def algR (c : ℝ) (k n : ℕ) (hn : 1 ≤ n) (step : ℕ → CoinAlg n → CoinAlg n) : ℕ → CoinAlg n
  | H =>
    if h : H = 0 ∨ (H : ℝ) ≤ (12 * Lam c k n H ^ 2) ^ 2 * n then trivCoin n hn
    else step H (algR c k n hn step (min ⌈4 * qOf c k n H * H⌉₊ (H - 1)))
termination_by H => H
decreasing_by
  have : H ≠ 0 := fun h0 => h (Or.inl h0)
  exact lt_of_le_of_lt (min_le_right _ _) (by omega)

theorem trivCoin_hom (n : ℕ) (hn : 1 ≤ n) : CoinHom (trivCoin n hn) := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem trivCoin_memBits (n : ℕ) (hn : 1 ≤ n) : (trivCoin n hn).toMachine.memBits ≤ 0 := by
  show Real.logb 2 (Fintype.card (Unit × Unit)) ≤ 0
  simp

/-- P0173's `exists_machineIn` for the explicit recursion (same proof). -/
theorem algR_spec {c : ℝ} {k n : ℕ} (hn : 1 ≤ n) (step : ℕ → CoinAlg n → CoinAlg n)
    (hstep : ∀ T : ℕ, n ≤ T → (n : ℝ) / T ≤ qOf c k n T →
      ∀ A : CoinAlg n, CoinHom A → ∀ RB : ℝ,
        (∀ ℓ : LossSeq n, regret A.toMachine ℓ ⌈4 * qOf c k n T * T⌉₊ ≤ RB) →
        CoinHom (step T A) ∧
        (step T A).toMachine.memBits ≤ A.toMachine.memBits + c * Lg n T ^ k ∧
        ∀ ℓ : LossSeq n, regret (step T A).toMachine ℓ T ≤
          c * Lg n T ^ k * (Real.sqrt (n * T / qOf c k n T) + RB)) :
    ∀ H, 1 ≤ H → CoinHom (algR c k n hn step H) ∧
      (algR c k n hn step H).toMachine.memBits ≤ (Nat.log 2 H : ℝ) * Lam c k n H ∧
      ∀ ℓ : LossSeq n, regret (algR c k n hn step H).toMachine ℓ H ≤ 12 * Lam c k n H ^ 2 * Real.sqrt (n * H) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ih =>
  intro hH1
  set Λ := Lam c k n H with hΛdef
  have hΛ : 1 ≤ Λ := one_le_Lam hn hH1
  by_cases hsmall : (H : ℝ) ≤ (12 * Λ ^ 2) ^ 2 * n
  · have hdef : algR c k n hn step H = trivCoin n hn := by
      rw [algR, dif_pos (Or.inr hsmall)]
    rw [hdef]
    refine ⟨trivCoin_hom n hn, ?_, fun ℓ => ?_⟩
    · exact (trivCoin_memBits n hn).trans (by positivity)
    · calc regret (trivCoin n hn).toMachine ℓ H ≤ H := regret_le _ _ _
        _ = Real.sqrt H * Real.sqrt H := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ (12 * Λ ^ 2 * Real.sqrt n) * Real.sqrt H := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
            exact hsmall
        _ = 12 * Λ ^ 2 * Real.sqrt (n * H) := by rw [Real.sqrt_mul (by positivity)]; ring
  · push Not at hsmall
    set q : ℝ := qOf c k n H with hqdef
    have hq : q = 1 / (32 * Λ ^ 2) := rfl
    have hqpos : 0 < q := by rw [hq]; positivity
    have hHbig : (144 : ℝ) * Λ ^ 4 * n < H := by nlinarith
    have hΛ4 : (1 : ℝ) ≤ Λ ^ 4 := one_le_pow₀ hΛ
    have hΛ2 : (1 : ℝ) ≤ Λ ^ 2 := one_le_pow₀ hΛ
    have hH144 : (144 : ℝ) < H := by nlinarith
    have hnH : n ≤ H := by exact_mod_cast (show (n : ℝ) ≤ H by nlinarith)
    -- the inner horizon
    set H' := ⌈4 * q * H⌉₊ with hH'
    have h4q : 4 * q * H = H / (8 * Λ ^ 2) := by rw [hq]; field_simp; ring
    have h4q1 : 1 ≤ 4 * q * H := by
      rw [h4q, le_div_iff₀ (by positivity)]; nlinarith
    have hH'1 : 1 ≤ H' := by
      rw [hH']; exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    have hH'le : (H' : ℝ) ≤ 8 * q * H := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 4 * q * H by positivity)
      linarith
    have hH'half : 2 * H' ≤ H := by
      have h8 : 8 * q * H ≤ H / 4 := by
        rw [show 8 * q * H = 2 * (4 * q * H) by ring, h4q]
        have : (H : ℝ) / (8 * Λ ^ 2) ≤ H / 8 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
        linarith
      have : (2 * H' : ℝ) ≤ H := by linarith
      exact_mod_cast this
    have hH'lt : H' < H := by omega
    -- the explicit recursion takes exactly this step
    have hnext : min ⌈4 * qOf c k n H * H⌉₊ (H - 1) = H' := by
      rw [← hqdef, ← hH']; exact min_eq_left (by omega)
    have hdef : algR c k n hn step H = step H (algR c k n hn step H') := by
      have hns : ¬ (H = 0 ∨ (H : ℝ) ≤ (12 * Lam c k n H ^ 2) ^ 2 * n) := by
        rintro (h0 | h0)
        · omega
        · rw [← hΛdef] at h0; linarith
      rw [algR, dif_neg hns, hnext]
    obtain ⟨hMBc, hMBm, hMBr⟩ := ih H' hH'lt hH'1
    have hLm : Lam c k n H' ≤ Λ := Lam_mono hn hH'1 hH'lt.le
    have hLm0 : 0 ≤ Lam c k n H' := le_trans zero_le_one (one_le_Lam hn hH'1)
    have hMBr' : ∀ ℓ : LossSeq n, regret (algR c k n hn step H').toMachine ℓ ⌈4 * qOf c k n H * H⌉₊ ≤
        12 * Λ ^ 2 * Real.sqrt (n * H') := by
      intro ℓ
      calc regret (algR c k n hn step H').toMachine ℓ ⌈4 * qOf c k n H * H⌉₊
            = regret (algR c k n hn step H').toMachine ℓ H' := rfl
        _ ≤ 12 * Lam c k n H' ^ 2 * Real.sqrt (n * H') := hMBr ℓ
        _ ≤ 12 * Λ ^ 2 * Real.sqrt (n * H') := by
            gcongr
    have hnq : (n : ℝ) / H ≤ qOf c k n H := by
      rw [← hqdef, hq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    obtain ⟨hMc, hMm, hMr⟩ := hstep H hnH hnq (algR c k n hn step H') hMBc
      (12 * Λ ^ 2 * Real.sqrt (n * H')) hMBr'
    have hle := cLg_le_Lam (c := c) (k := k) hn hH1 (le_refl H)
    rw [hdef]
    refine ⟨hMc, ?_, fun ℓ => ?_⟩
    · -- memory: log₂ H' + 1 ≤ log₂ H
      have hlog : (Nat.log 2 H' : ℝ) + 1 ≤ Nat.log 2 H := by
        have : Nat.log 2 H' + 1 ≤ Nat.log 2 H := by
          calc Nat.log 2 H' + 1 = Nat.log 2 (H' * 2) :=
                (Nat.log_mul_base (by norm_num) (by omega)).symm
            _ ≤ Nat.log 2 H := Nat.log_mono_right (by omega)
        exact_mod_cast this
      calc (step H (algR c k n hn step H')).toMachine.memBits
            ≤ (algR c k n hn step H').toMachine.memBits + c * Lg n H ^ k := hMm
        _ ≤ (Nat.log 2 H' : ℝ) * Lam c k n H' + Λ := add_le_add hMBm hle
        _ ≤ (Nat.log 2 H' : ℝ) * Λ + Λ := by
            gcongr
        _ = ((Nat.log 2 H' : ℝ) + 1) * Λ := by ring
        _ ≤ (Nat.log 2 H : ℝ) * Λ := mul_le_mul_of_nonneg_right hlog (by linarith)
    · have hX : 0 ≤ Real.sqrt (n * H / q) + 12 * Λ ^ 2 * Real.sqrt (n * H') := by positivity
      calc regret (step H (algR c k n hn step H')).toMachine ℓ H
            ≤ c * Lg n H ^ k * (Real.sqrt (n * H / q) + 12 * Λ ^ 2 * Real.sqrt (n * H')) := hMr ℓ
        _ ≤ Λ * (Real.sqrt (n * H / q) + 12 * Λ ^ 2 * Real.sqrt (n * H')) :=
            mul_le_mul_of_nonneg_right hle hX
        _ ≤ 12 * Λ ^ 2 * Real.sqrt (n * H) := by
            apply step_arith hΛ (by positivity) (by positivity) hq
            calc (n : ℝ) * H' ≤ n * (8 * q * H) := mul_le_mul_of_nonneg_left hH'le (by positivity)
              _ = 8 * q * (n * H) := by ring

/-- **The explicit family**: the explicit recursion at horizon `T` for `2 ≤ n ≤ T`, P0161's one-state machine
otherwise. -/
noncomputable def famR (c : ℝ) (k : ℕ) (step : ∀ n : ℕ, 1 ≤ n → ℕ → CoinAlg n → CoinAlg n) : Family :=
  fun n T hn => if 2 ≤ n ∧ n ≤ T then (algR c k n hn (step n hn) T).toMachine else triv n hn

/-- P0173's `minimax_of_StepAtIn` for the explicit family (same proof). -/
theorem famR_spec {c : ℝ} {k : ℕ} (step : ∀ n : ℕ, 1 ≤ n → ℕ → CoinAlg n → CoinAlg n)
    (hstep : ∀ (n : ℕ) (hn : 1 ≤ n) (T : ℕ), n ≤ T → (n : ℝ) / T ≤ qOf c k n T →
      ∀ A : CoinAlg n, CoinHom A → ∀ RB : ℝ,
        (∀ ℓ : LossSeq n, regret A.toMachine ℓ ⌈4 * qOf c k n T * T⌉₊ ≤ RB) →
        CoinHom (step n hn T A) ∧
        (step n hn T A).toMachine.memBits ≤ A.toMachine.memBits + c * Lg n T ^ k ∧
        ∀ ℓ : LossSeq n, regret (step n hn T A).toMachine ℓ T ≤
          c * Lg n T ^ k * (Real.sqrt (n * T / qOf c k n T) + RB)) :
    (∀ n T hn, (famR c k step n T hn).IsHomogeneous) ∧
      MemoryBound (famR c k step) (2 * max c 1 * 2 ^ k) (k + 1) ∧
      RegretBound (famR c k step) fun n T => 12 * max c 1 ^ 2 * 4 ^ k * Real.sqrt (n * T) *
        Real.log (n * T) ^ (2 * k) := by
  classical
  set F := famR c k step
  have hspec : ∀ n T (hn : 1 ≤ n) (h : 2 ≤ n ∧ n ≤ T), F n T hn = (algR c k n hn (step n hn) T).toMachine := by
    intro n T hn h; simp only [F, famR, if_pos h]
  have htriv : ∀ n T (hn : 1 ≤ n) (h : ¬ (2 ≤ n ∧ n ≤ T)), F n T hn = triv n hn := by
    intro n T hn h; simp only [F, famR, if_neg h]
  have hR := fun n (hn : 1 ≤ n) T (hT : 1 ≤ T) => algR_spec hn (step n hn) (hstep n hn) T hT
  set c₁ := max c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hLam : ∀ n T, 2 ≤ n → n ≤ T →
      Lam c k n T ≤ c₁ * 2 ^ k * Real.log ((n : ℝ) * T) ^ k := by
    intro n T h2 hnT
    have hl := one_le_log h2 hnT
    unfold Lam Lg
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k)
      (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro n T hn
    by_cases h : 2 ≤ n ∧ n ≤ T
    · rw [hspec n T hn h]
      exact toMachine_isHomogeneous (hR n hn T (by omega)).1
    · rw [htriv n T hn h]; exact triv_isHomogeneous n hn
  · intro n T hn hnT
    have hl0 : 0 ≤ Real.log ((n : ℝ) * T) := Lg_nonneg hn (le_trans hn hnT)
    by_cases h : 2 ≤ n ∧ n ≤ T
    · rw [hspec n T hn h]
      have hm := (hR n hn T (by omega)).2.1
      have hΛ0 : 0 ≤ Lam c k n T := le_trans zero_le_one (one_le_Lam hn (le_trans hn hnT))
      calc _ ≤ (Nat.log 2 T : ℝ) * Lam c k n T := hm
        _ ≤ (2 * Real.log ((n : ℝ) * T)) * (c₁ * 2 ^ k * Real.log ((n : ℝ) * T) ^ k) :=
            mul_le_mul (natLog_le_two_log hn hnT) (hLam n T h.1 hnT) hΛ0 (by positivity)
        _ = 2 * c₁ * 2 ^ k * Real.log ((n : ℝ) * T) ^ (k + 1) := by ring
    · rw [htriv n T hn h, triv_memBits]; positivity
  · intro n T hn hnT ℓ
    have hl0 : 0 ≤ Real.log ((n : ℝ) * T) := Lg_nonneg hn (le_trans hn hnT)
    by_cases h : 2 ≤ n ∧ n ≤ T
    · rw [hspec n T hn h]
      have hr := (hR n hn T (by omega)).2.2 ℓ
      have hΛ1 := one_le_Lam (c := c) (k := k) hn (le_trans hn hnT)
      have hΛ2 : Lam c k n T ^ 2 ≤ c₁ ^ 2 * 4 ^ k * Real.log ((n : ℝ) * T) ^ (2 * k) := by
        calc Lam c k n T ^ 2 ≤ (c₁ * 2 ^ k * Real.log ((n : ℝ) * T) ^ k) ^ 2 :=
              pow_le_pow_left₀ (by linarith) (hLam n T h.1 hnT) 2
          _ = c₁ ^ 2 * 4 ^ k * Real.log ((n : ℝ) * T) ^ (2 * k) := by
              rw [show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
                pow_mul]; ring
      calc _ ≤ 12 * Lam c k n T ^ 2 * Real.sqrt (n * T) := hr
        _ ≤ 12 * (c₁ ^ 2 * 4 ^ k * Real.log ((n : ℝ) * T) ^ (2 * k)) * Real.sqrt (n * T) := by
            gcongr
        _ = 12 * c₁ ^ 2 * 4 ^ k * Real.sqrt (n * T) * Real.log ((n : ℝ) * T) ^ (2 * k) := by ring
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [regret_one]; positivity

end Rec

/-- **The explicit family of the final proof.** -/
noncomputable def famE : Family := famR cE kE stepE

/-- **`famE` meets P0001's target with explicit constants** (no `Classical.choose` at the level of the family or
of the recursion). -/
theorem famE_spec :
    (∀ n T hn, (famE n T hn).IsHomogeneous) ∧
      MemoryBound famE (2 * max cE 1 * 2 ^ kE) (kE + 1) ∧
      RegretBound famE fun n T => 12 * max cE 1 ^ 2 * 4 ^ kE * Real.sqrt (n * T) *
        Real.log (n * T) ^ (2 * kE) :=
  famR_spec stepE stepE_spec

theorem famE_minimax : MinimaxPolylogAchievable :=
  ⟨famE, famE_spec.1, ⟨_, _, famE_spec.2.1⟩, ⟨_, _, famE_spec.2.2⟩⟩

end Audit3E

#print axioms Audit3E.famE_spec
#print axioms Audit3E.famE_minimax
