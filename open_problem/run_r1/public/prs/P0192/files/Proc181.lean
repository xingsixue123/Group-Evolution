import Pool.P0192.SubBridge
import Pool.P0181.Proc
import Pool.P0129.ProbeCost

/-!
# C2 for P0181's process: BASE's policy loss is the loss of `Sub (toMachine BASE) γ`, `γ = #BASE positions / S`

In P0181's round-level process, BASE (`P.AB`) updates only on rounds whose position coin is a BASE position, with
the action/update coins of the round. Under P0181's round-coin weight `wR` (uniform position and draw coin, BASE's coin
laws) the flag and BASE's coins are independent (`prodLaw_wR`), so the generic bridge applies:

* `sum_bPol_eq_cumLoss`: the `wR`-weighted `Σ_{u<T} bPol u` (P0181's BASE policy loss) equals the expected
  cumulative loss of `Sub (P.AB.toMachine) γB` over `T` rounds;
* `sum_bPol_sub_le_fixed`: against any arm `i`, the weighted `Σ_{u<T} (bPol u − ℓ_u(i))` is at most
  `(1/γB)(ρ + T(1+γB)^T/2^(H+1))` when BASE is homogeneous (P0173's `CoinHom`) and `P.AB.toMachine` has regret `≤ ρ`
  on every prefix `m ≤ min(T, H)`.

Coin sequences of length `T` are extended to `ℕ` by a fixed coin `rc0` (P0181's process reads `ω : ℕ → RC P`;
rounds `≥ T` do not matter for rounds `< T`, P0181's `sB_congr`).
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0055 Pool.P0181 Pool.P0192

namespace Pool.P0192

attribute [local instance] CoinAlg.fS CoinAlg.fY CoinAlg.fZ

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Par n ι)

/-- The fraction of BASE positions. -/
noncomputable def γB : ℝ := ((univ.filter fun y => P.isBase y = true).card : ℝ) / P.S

theorem γB_nonneg : 0 ≤ γB P := by unfold γB; positivity

theorem γB_le_one : γB P ≤ 1 := by
  unfold γB
  rcases Nat.eq_zero_or_pos P.S with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (by simp)

/-- Under `wR`, the BASE flag of the position and BASE's two coins are independent. -/
theorem prodLaw_wR (hS : 0 < P.S) (hN : 0 < P.N) :
    ProdLaw P.AB (wR P) (γB P) (fun rc => P.isBase rc.1) (fun rc => rc.2.2.1) (fun rc => rc.2.2.2) := by
  intro g
  unfold wR
  simp only [Fintype.sum_prod_type]
  have hS' : (P.S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hN' : (P.N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  -- the draw coin integrates out
  have hd : ∀ y : Fin P.S, ∑ _d : Fin P.N, ∑ yB, ∑ zB,
      1 / (P.S : ℝ) * (1 / (P.N : ℝ)) * (P.AB.μ yB).toReal * (P.AB.ν zB).toReal * g (P.isBase y) yB zB =
      ∑ yB, ∑ zB, 1 / (P.S : ℝ) * ((P.AB.μ yB).toReal * (P.AB.ν zB).toReal * g (P.isBase y) yB zB) := by
    intro y
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun yB _ => Finset.sum_congr rfl fun zB _ => ?_
    field_simp
  simp only [hd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun yB _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun zB _ => ?_
  -- the position sum: a fraction γB of BASE positions
  have hsplit : ∑ y : Fin P.S, 1 / (P.S : ℝ) * ((P.AB.μ yB).toReal * (P.AB.ν zB).toReal * g (P.isBase y) yB zB) =
      1 / (P.S : ℝ) * ((P.AB.μ yB).toReal * (P.AB.ν zB).toReal) *
        ∑ y : Fin P.S, (if P.isBase y = true then g true yB zB else g false yB zB) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases P.isBase y <;> simp <;> ring
  rw [hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin P.S)))
    (fun y => P.isBase y = true)
  have h2 : ((univ.filter fun y => P.isBase y = true).card : ℝ) +
      (((univ : Finset (Fin P.S)).filter fun y => ¬ P.isBase y = true).card : ℝ) = P.S := by
    have := hc.trans (by simp : (univ : Finset (Fin P.S)).card = P.S)
    exact_mod_cast this
  have hc' : (((univ : Finset (Fin P.S)).filter fun y => ¬ P.isBase y = true).card : ℝ) =
      P.S - ((univ.filter fun y => P.isBase y = true).card : ℝ) := by linarith
  rw [hc']
  unfold γB
  field_simp

/-- P0181's BASE state, for any coin sequence `ω` agreeing with `ω'` below `t`, is the generic `baseRun` on the
prefixes of `ω'`. -/
theorem sB_eq_baseRun (ℓ : LossSeq n) {t : ℕ} (ω : ℕ → RC P) (ω' : Fin t → RC P)
    (hag : ∀ v (hv : v < t), ω v = ω' ⟨v, hv⟩) :
    ∀ u (h : u ≤ t), sB P ℓ ω u =
      baseRun P.AB ℓ (fun rc => P.isBase rc.1) (fun rc => rc.2.2.1) (fun rc => rc.2.2.2) u (pre h ω') := by
  intro u
  induction u with
  | zero => intro _; rfl
  | succ u ih =>
    intro h
    have hlast : pre h ω' (Fin.last u) = ω u := (hag u (by omega)).symm
    have hinit : Fin.init (pre h ω') = pre (Nat.le_of_succ_le h) ω' := by funext j; rfl
    simp only [sB, baseRun, hlast, hinit, ih (Nat.le_of_succ_le h)]

theorem pre_self {t : ℕ} (ω' : Fin t → RC P) : pre (le_refl t) ω' = ω' := rfl

/-- P0181's BASE policy loss at round `t` is the generic `pol` at `baseRun t ω'`. -/
theorem bPol_eq_pol (ℓ : LossSeq n) {t : ℕ} (ω : ℕ → RC P) (ω' : Fin t → RC P)
    (hag : ∀ v (hv : v < t), ω v = ω' ⟨v, hv⟩) :
    bPol P ℓ ω t =
      pol P.AB ℓ t (baseRun P.AB ℓ (fun rc => P.isBase rc.1) (fun rc => rc.2.2.1) (fun rc => rc.2.2.2) t ω') := by
  unfold bPol pol
  rw [sB_eq_baseRun P ℓ ω ω' hag t le_rfl, pre_self]

/-- Any weight equal to `wR` satisfies the product law. -/
theorem prodLaw_of_eq (hS : 0 < P.S) (hN : 0 < P.N) {w0 : RC P → ℝ} (hw : ∀ rc, w0 rc = wR P rc) :
    ProdLaw P.AB w0 (γB P) (fun rc => P.isBase rc.1) (fun rc => rc.2.2.1) (fun rc => rc.2.2.2) := by
  have : w0 = wR P := funext hw
  subst this
  exact prodLaw_wR P hS hN

/-- **C2, per round.** For any weight `w0 = wR` and any extension rule `E` of coin prefixes to `ℕ` (agreeing with the
prefix), the expected BASE policy loss at round `t` is the expected loss of `Sub (P.AB.toMachine) γB` at round `t`. -/
theorem expect_bPol_eq_expLoss (hS : 0 < P.S) (hN : 0 < P.N) {w0 : RC P → ℝ} (hw : ∀ rc, w0 rc = wR P rc)
    (ℓ : LossSeq n) (t : ℕ) (E : (Fin t → RC P) → ℕ → RC P)
    (hE : ∀ ω' v (hv : v < t), E ω' v = ω' ⟨v, hv⟩) :
    ∑ ω' : Fin t → RC P, pw w0 ω' * bPol P ℓ (E ω') t =
      (Sub P.AB.toMachine (γB P) (γB_nonneg P) (γB_le_one P)).expLoss ℓ t := by
  rw [expLoss_Sub_eq_coins w0 ℓ (γB_nonneg P) (γB_le_one P) (prodLaw_of_eq P hS hN hw) t]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [bPol_eq_pol P ℓ (E ω') ω' (hE ω')]

/-- **C2, summed.** `Σ_{t<T} E[bPol_t]` (prefix expectations) is the expected cumulative loss of
`Sub (P.AB.toMachine) γB`, and against any arm `i`, `Σ_{t<T} E[bPol_t − ℓ_t(i)] ≤ regret (Sub …) ℓ T`. -/
theorem sum_expect_bPol_sub_le_regret (hS : 0 < P.S) (hN : 0 < P.N) {w0 : RC P → ℝ}
    (hw : ∀ rc, w0 rc = wR P rc) (ℓ : LossSeq n) (T : ℕ) (E : (t : ℕ) → (Fin t → RC P) → ℕ → RC P)
    (hE : ∀ t ω' v (hv : v < t), E t ω' v = ω' ⟨v, hv⟩) (i : Fin n) :
    ∑ t ∈ Finset.range T, ∑ ω' : Fin t → RC P, pw w0 ω' * (bPol P ℓ (E t ω') t - ((ℓ t i).toNat : ℝ)) ≤
      regret (Sub P.AB.toMachine (γB P) (γB_nonneg P) (γB_le_one P)) ℓ T := by
  have h1 := (prodLaw_of_eq P hS hN hw).sum_one
  have hsum : ∀ t, ∑ ω' : Fin t → RC P, pw w0 ω' * (bPol P ℓ (E t ω') t - ((ℓ t i).toNat : ℝ)) =
      (Sub P.AB.toMachine (γB P) (γB_nonneg P) (γB_le_one P)).expLoss ℓ t - ((ℓ t i).toNat : ℝ) := by
    intro t
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [expect_bPol_eq_expLoss P hS hN hw ℓ t (E t) (hE t), ← Finset.sum_mul, sum_pw_one h1, one_mul]
  simp only [hsum, Finset.sum_sub_distrib]
  unfold regret
  linarith [bestLoss_le_cumLoss ℓ T i, show cumLoss ℓ T i = ∑ t ∈ Finset.range T, ((ℓ t i).toNat : ℝ) from rfl]

/-- **C2 bound.** With at least one BASE position and a homogeneous BASE (P0173's `CoinHom`) whose machine has regret
`≤ ρ` on every prefix `m ≤ min(T, H)` of every loss sequence: `Σ_{t<T} E[bPol_t − ℓ_t(i)] ≤
(1/γB)(ρ + T(1+γB)^T/2^(H+1))`, `γB = #BASE positions / S` (P0067). -/
theorem sum_expect_bPol_sub_le_fixed [NeZero n] (hS : 0 < P.S) (hN : 0 < P.N)
    (hB : 0 < (univ.filter fun y => P.isBase y = true).card) (hA : Pool.P0173.CoinHom P.AB)
    {w0 : RC P → ℝ} (hw : ∀ rc, w0 rc = wR P rc) (ℓ : LossSeq n) (T H : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hR : ∀ (ℓ' : LossSeq n) m, m ≤ T → m ≤ H → regret P.AB.toMachine ℓ' m ≤ ρ)
    (E : (t : ℕ) → (Fin t → RC P) → ℕ → RC P) (hE : ∀ t ω' v (hv : v < t), E t ω' v = ω' ⟨v, hv⟩) (i : Fin n) :
    ∑ t ∈ Finset.range T, ∑ ω' : Fin t → RC P, pw w0 ω' * (bPol P ℓ (E t ω') t - ((ℓ t i).toNat : ℝ)) ≤
      (1 / γB P) * (ρ + T * ((1 + γB P) ^ T / 2 ^ (H + 1))) := by
  have hγ : 0 < γB P := by
    unfold γB
    have : (0 : ℝ) < P.S := by exact_mod_cast hS
    have : (0 : ℝ) < ((univ.filter fun y => P.isBase y = true).card : ℝ) := by exact_mod_cast hB
    positivity
  exact (sum_expect_bPol_sub_le_regret P hS hN hw ℓ T E hE i).trans
    (Pool.P0067.regret_Sub_le_fixed P.AB.toMachine (Pool.P0173.toMachine_isHomogeneous hA) hγ (γB_le_one P)
      ℓ T H ρ hρ hR)

/-- **C2 bound, in P0129's `expect` notation** (P0092's coin weights `wgt ν`), for any coin law `ν` whose real weights
are P0181's `wR`. -/
theorem sum_expect_bPol_sub_le_fixed' [NeZero n] (hS : 0 < P.S) (hN : 0 < P.N)
    (hB : 0 < (univ.filter fun y => P.isBase y = true).card) (hA : Pool.P0173.CoinHom P.AB)
    (ν : PMF (RC P)) (hν : ∀ rc, (ν rc).toReal = wR P rc) (ℓ : LossSeq n) (T H : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hR : ∀ (ℓ' : LossSeq n) m, m ≤ T → m ≤ H → regret P.AB.toMachine ℓ' m ≤ ρ)
    (E : (t : ℕ) → (Fin t → RC P) → ℕ → RC P) (hE : ∀ t ω' v (hv : v < t), E t ω' v = ω' ⟨v, hv⟩) (i : Fin n) :
    ∑ t ∈ Finset.range T, Pool.P0129.expect ν t (fun ω' => bPol P ℓ (E t ω') t - ((ℓ t i).toNat : ℝ)) ≤
      (1 / γB P) * (ρ + T * ((1 + γB P) ^ T / 2 ^ (H + 1))) :=
  sum_expect_bPol_sub_le_fixed P hS hN hB hA (w0 := fun rc => (ν rc).toReal) hν ℓ T H ρ hρ hR E hE i

end Pool.P0192
