import Pool.P0181.Proc
import Pool.P0134.Tools

/-!
# P0166's C1 identity summed over rounds and coins (the first step of C9)

For P0181's round-level process with round coins of weight `wR` (uniform position and draw coin, BASE's coin laws),
the coin vectors of horizon `T` carry the product weight `Pool.P0070.wR (wR P)`; `Ex P rc0 T F` is the expectation
of `F` (a function of the whole coin sequence, extended by a fixed coin `rc0` after `T`).

* `sum_wR`, `sum_wRT`, `Ex_const`, `Ex_add`, `Ex_sub`, `Ex_sum`: the weights are a probability law; `Ex` is linear.
* `sum_wR_resample`: redrawing one coordinate from its law does not change the expectation (P0134's
  `sum_wR_coord` in both directions).
* **`Ex_loss_eq`**: the expected realized loss of round `u < T` equals the expectation of P0181's `condLoss`.
* `slotPart`, `nSB`, `nE`, `nSB_add_nE`, `posVal_split`, **`condLoss_sub`**: P0181's C1 rearranged:
  `condLoss − c = (nE/S)(aPol − c) + (1/S)·Σ_y slotPart y + (nSB/S)(bPol − c)`.
* **`regret_split`**: summed over rounds `u < T` and over coins, for every comparator arm `i`.
-/

open Finset Pool.P0001 Pool.P0050

namespace Pool.P0188

open Pool.P0181

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Par n ι) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool)

theorem wR_nonneg (rc : RC P) : 0 ≤ wR P rc := by
  unfold wR; positivity

theorem sum_wR (hS : 0 < P.S) (hN : 0 < P.N) : ∑ rc : RC P, wR P rc = 1 := by
  have hμ : ∑ yB : P.AB.Y, (P.AB.μ yB).toReal = 1 := Pool.P0092.sum_toReal_one P.AB.μ
  have hν : ∑ zB : P.AB.Z, (P.AB.ν zB).toReal = 1 := Pool.P0092.sum_toReal_one P.AB.ν
  have hSr : (0 : ℝ) < P.S := by exact_mod_cast hS
  have hNr : (0 : ℝ) < P.N := by exact_mod_cast hN
  unfold wR
  simp only [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hν, hμ, mul_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The coin sequence of a horizon-`T` coin vector, extended by a fixed coin `rc0` after `T`. -/
def extW (rc0 : RC P) {T : ℕ} (ω : Fin T → RC P) : ℕ → RC P :=
  fun u => if h : u < T then ω ⟨u, h⟩ else rc0

open Classical in
theorem extW_update (rc0 : RC P) {T : ℕ} (ω : Fin T → RC P) (a : Fin T) (z : RC P) :
    extW P rc0 (Function.update ω a z) = Function.update (extW P rc0 ω) a.1 z := by
  funext u
  unfold extW
  by_cases hu : u < T
  · rw [dif_pos hu]
    by_cases hua : u = a.1
    · subst hua; simp
    · rw [Function.update_of_ne hua, dif_pos hu, Function.update_of_ne]
      intro h; exact hua (by rw [← h])
  · rw [dif_neg hu, Function.update_of_ne (by omega), dif_neg hu]

/-- The realized loss of round `u`. -/
noncomputable def lossAt (ω : ℕ → RC P) (u : ℕ) : ℝ := ((ℓ u (play P ℓ ω ωs φ u)).toNat : ℝ)

open Classical in
/-- `condLoss` at round `u` does not read the coin of round `u`. -/
theorem condLoss_update (ω : ℕ → RC P) (u : ℕ) (z : RC P) :
    condLoss P ℓ ωs φ (Function.update ω u z) u = condLoss P ℓ ωs φ ω u := by
  unfold condLoss
  simp only [Function.update_idem]

/-- Expectation of a function of the coin sequence over horizon-`T` coin vectors. -/
noncomputable def Ex (rc0 : RC P) (T : ℕ) (F : (ℕ → RC P) → ℝ) : ℝ :=
  ∑ ω : Fin T → RC P, Pool.P0070.wR (wR P) ω * F (extW P rc0 ω)

open Classical in
theorem resample_le (hS : 0 < P.S) (hN : 0 < P.N) {T : ℕ} (a : Fin T) (G : (Fin T → RC P) → ℝ) :
    ∑ ω : Fin T → RC P, Pool.P0070.wR (wR P) ω * G ω ≤
      ∑ ω : Fin T → RC P, Pool.P0070.wR (wR P) ω *
        ∑ z : RC P, wR P z * G (Function.update ω a z) :=
  Pool.P0134.sum_wR_coord (wR P) (wR_nonneg P) (sum_wR P hS hN) a G _
    (fun yy z => by simp only [Function.update_idem]) (fun yy => le_rfl)

open Classical in
/-- **Redrawing one coordinate does not change the expectation** (both directions of P0134's `sum_wR_coord`). -/
theorem sum_wR_resample (hS : 0 < P.S) (hN : 0 < P.N) {T : ℕ} (a : Fin T) (G : (Fin T → RC P) → ℝ) :
    ∑ ω : Fin T → RC P, Pool.P0070.wR (wR P) ω * G ω =
      ∑ ω : Fin T → RC P, Pool.P0070.wR (wR P) ω *
        ∑ z : RC P, wR P z * G (Function.update ω a z) := by
  have h1 := resample_le P hS hN a G
  have h2 := resample_le P hS hN a (fun ω => -G ω)
  simp only [mul_neg, Finset.sum_neg_distrib] at h2
  linarith

/-- The product weights sum to one. -/
theorem sum_wRT (hS : 0 < P.S) (hN : 0 < P.N) (T : ℕ) :
    ∑ ω : Fin T → RC P, Pool.P0070.wR (wR P) ω = 1 := by
  unfold Pool.P0070.wR
  rw [← Fintype.prod_sum (fun (_ : Fin T) (rc : RC P) => wR P rc)]
  simp [sum_wR P hS hN]

theorem Ex_const (hS : 0 < P.S) (hN : 0 < P.N) (rc0 : RC P) (T : ℕ) (c : ℝ) :
    Ex P rc0 T (fun _ => c) = c := by
  unfold Ex; rw [← Finset.sum_mul, sum_wRT P hS hN, one_mul]

theorem Ex_add (rc0 : RC P) (T : ℕ) (F G : (ℕ → RC P) → ℝ) :
    Ex P rc0 T (fun ω => F ω + G ω) = Ex P rc0 T F + Ex P rc0 T G := by
  unfold Ex; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem Ex_sub (rc0 : RC P) (T : ℕ) (F G : (ℕ → RC P) → ℝ) :
    Ex P rc0 T (fun ω => F ω - G ω) = Ex P rc0 T F - Ex P rc0 T G := by
  unfold Ex; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem Ex_sum (rc0 : RC P) (T : ℕ) {κ : Type*} (s : Finset κ) (F : κ → (ℕ → RC P) → ℝ) :
    Ex P rc0 T (fun ω => ∑ k ∈ s, F k ω) = ∑ k ∈ s, Ex P rc0 T (F k) := by
  unfold Ex
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- **The expected loss of round `u < T` is the expectation of `condLoss`** (the coin of round `u` is redrawn
independently of the earlier ones). -/
theorem Ex_loss_eq (hS : 0 < P.S) (hN : 0 < P.N) (rc0 : RC P) {T u : ℕ} (hu : u < T) :
    Ex P rc0 T (fun ω => lossAt P ℓ ωs φ ω u) = Ex P rc0 T (fun ω => condLoss P ℓ ωs φ ω u) := by
  classical
  unfold Ex
  rw [sum_wR_resample P hS hN ⟨u, hu⟩ (fun ω => lossAt P ℓ ωs φ (extW P rc0 ω) u)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [extW_update]
  rfl

/-- Slot part of a position's value: occupant (or BASE on an empty/retired slot) minus BASE's policy loss. -/
noncomputable def slotPart (ω : ℕ → RC P) (u : ℕ) (y : Fin P.S) : ℝ :=
  if P.isSlot y then posVal P ℓ ωs φ ω u y - bPol P ℓ ω u else 0

/-- Number of slot or BASE positions (`(q + q_B)·S`). -/
def nSB : ℕ := (univ.filter (fun y : Fin P.S => (P.isSlot y || P.isBase y) = true)).card

/-- Number of exploitation positions (`(1 − q − q_B)·S`). -/
def nE : ℕ := (univ.filter (fun y : Fin P.S => isExp P y = true)).card

theorem nSB_add_nE : nSB P + nE P = P.S := by
  unfold nSB nE isExp
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin P.S)))
    (fun y => (P.isSlot y || P.isBase y) = true)
  rw [card_univ, Fintype.card_fin] at this
  have h2 : (univ.filter (fun y : Fin P.S => (!(P.isSlot y || P.isBase y)) = true)).card =
      (univ.filter (fun y : Fin P.S => ¬ ((P.isSlot y || P.isBase y) = true))).card := by
    congr 1
  rw [h2]; exact this

theorem posVal_split (ω : ℕ → RC P) (u : ℕ) (y : Fin P.S) :
    posVal P ℓ ωs φ ω u y = slotPart P ℓ ωs φ ω u y +
      (if (P.isSlot y || P.isBase y) = true then bPol P ℓ ω u else 0) +
      (if isExp P y = true then aPol P ℓ ωs φ ω u else 0) := by
  unfold slotPart isExp posVal
  by_cases h1 : P.isSlot y = true
  · simp [h1]
  · by_cases h2 : P.isBase y = true
    · simp [h1, h2]
    · simp [h1, h2]

/-- **C1, rearranged** (pointwise in the coins): for any comparator value `c`,
`condLoss − c = (nE/S)(aPol − c) + (1/S)·Σ_y slotPart y + (nSB/S)(bPol − c)`. -/
theorem condLoss_sub (hS : 0 < P.S) (hN : 0 < P.N) (ω : ℕ → RC P) (u : ℕ) (c : ℝ) :
    condLoss P ℓ ωs φ ω u - c =
      (nE P : ℝ) / P.S * (aPol P ℓ ωs φ ω u - c) + 1 / (P.S : ℝ) * ∑ y, slotPart P ℓ ωs φ ω u y +
        (nSB P : ℝ) / P.S * (bPol P ℓ ω u - c) := by
  rw [condLoss_eq P ℓ ωs φ hN ω u]
  simp only [posVal_split P ℓ ωs φ ω u, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
  have hc : ((nSB P : ℕ) : ℝ) + (nE P : ℝ) = P.S := by exact_mod_cast nSB_add_nE P
  have hSr : (0 : ℝ) < P.S := by exact_mod_cast hS
  unfold nSB nE at hc ⊢
  simp only [nsmul_eq_mul]
  have hS0 : (P.S : ℝ) ≠ 0 := hSr.ne'
  have hcS : c = c * (((#{y | (P.isSlot y || P.isBase y) = true} : ℕ) : ℝ) +
      ((#{y | isExp P y = true} : ℕ) : ℝ)) / P.S := by
    rw [hc]; field_simp
  conv_lhs => rw [hcS]
  field_simp
  ring

/-- **P0166's C1 identity summed over rounds and coins.** For every comparator arm `i` and horizon `T`, the
expected total loss of the process minus `i`'s total loss is the sum over rounds of the expected
`(nE/S)(aPol − ℓ_u(i)) + (1/S)·Σ_y slotPart + (nSB/S)(bPol − ℓ_u(i))`: ALG's policy regret with weight
`1 − q − q_B`, the slot (probing) term, and BASE's policy regret with weight `q + q_B`. -/
theorem regret_split (hS : 0 < P.S) (hN : 0 < P.N) (rc0 : RC P) (T : ℕ) (i : Fin n) :
    Ex P rc0 T (fun ω => ∑ u ∈ range T, lossAt P ℓ ωs φ ω u) - ∑ u ∈ range T, ((ℓ u i).toNat : ℝ) =
      ∑ u ∈ range T, Ex P rc0 T (fun ω =>
        (nE P : ℝ) / P.S * (aPol P ℓ ωs φ ω u - (ℓ u i).toNat) +
          1 / (P.S : ℝ) * ∑ y, slotPart P ℓ ωs φ ω u y +
          (nSB P : ℝ) / P.S * (bPol P ℓ ω u - (ℓ u i).toNat)) := by
  rw [Ex_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_range] at hu
  rw [Ex_loss_eq P ℓ ωs φ hS hN rc0 hu]
  have h := Ex_sub P rc0 T (fun ω => condLoss P ℓ ωs φ ω u) (fun _ => ((ℓ u i).toNat : ℝ))
  rw [Ex_const P hS hN] at h
  rw [← h]
  unfold Ex
  refine Finset.sum_congr rfl fun ω _ => ?_
  dsimp only
  rw [condLoss_sub P ℓ ωs φ hS hN]

end Pool.P0188
