-- evidence: other Ev.ctrue_zero_of_overflow
import Pool.P0097.SlotConc

open Finset Pool.P0088 Pool.P0097

/-- If every start pool before epoch `e` has more than `S` members, then `Ctrue` (the "true losses" of the cover
sandwich) is `0` for every copy, whatever its true losses `ℓ`: so `covered_true_of_good` then certifies covers under
all-zero data, not under the true losses. -/
theorem Ev.ctrue_zero_of_overflow {ι : Type*} [LinearOrder ι] (E : ι → ℕ) (θ : ℝ) (R : ℕ) [Fintype ι] (K : ℕ)
    {n : ℕ} (arm : ι → Fin n) (ℓ : ℕ → Fin n → ℝ) (B S : ℕ) (lev : ℕ → ℕ) (ord : Finset ι → List ι)
    (ωs : ι → Bool) (φ : ℕ → ℕ → Fin K → ι → Bool) {T : ℕ} (ω : Fin T → Fin S) (x : ι) (e : ℕ)
    (hover : ∀ a < e, S < (members (startOf E ωs (runO E θ R K arm ℓ B S lev ord ωs φ (ext S ω) a) a)).card) :
    Ctrue E θ R K arm ℓ B S lev ord ωs φ ω x e = 0 := by
  unfold Ctrue trueOn
  refine Finset.sum_eq_zero fun a ha => ?_
  have hlt : a < e := by simp at ha; omega
  have : x ∉ Lep E θ R K arm ℓ B S lev ord ωs φ (ext S ω) a := by
    unfold Lep obs
    rw [if_neg (by have := hover a hlt; omega)]
    simp
  rw [if_neg this]
