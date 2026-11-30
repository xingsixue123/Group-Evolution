import Pool.P0111.FOLaw

/-! Tests for P0111. -/

namespace Pool.P0111.Tests

open Pool.P0095 Pool.P0065

/-- Positive control: the capped layouts are compatible, here with members `{0, 1}` and `s = 1` (overflow: both
capped layouts observe nothing). -/
example : Pool.P0070.Compat (capOcc 1 (occLast 1 (0 : Fin 2)) Finset.univ) (capOcc 1 (occSort 1) Finset.univ) :=
  compat_cap 1 0 _

/-- **Negative control (why the cap / no-overflow restriction is needed).** Without the cap the two layouts are
NOT compatible on overflow: with `s = 1` and members `{0, 1}`, entry order shows `0` and copy-last shows `1`. -/
example : ¬ Pool.P0070.Compat (occLast 1 (0 : ℕ) (Finset.range 2)) (occSort 1 (Finset.range 2)) := by
  have h1 : occSort 1 (Finset.range 2) 0 = some 0 := by
    unfold occSort; rw [Finset.sort_range]; simp
  have h2 : occLast 1 (0 : ℕ) (Finset.range 2) 0 = some 1 := by
    unfold occLast
    have he : (Finset.range 2).erase 0 = {1} := by decide
    rw [he, Finset.sort_singleton]; simp
  intro h
  obtain ⟨y, hy⟩ := (h.same 0).2 ⟨0, h1⟩
  have : y = 0 := Subsingleton.elim _ _
  subst this
  rw [h2] at hy
  exact absurd (Option.some.inj hy) (by decide)

/-- Instantiation (not a behavioural test): `law_occSort_occLast` with the event "copy `c` is in some start pool at
unit `e`". The conclusion is the instantiated equality itself (its type is the statement with this `G`). -/
example {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ)
    (lev : ℕ → ℕ → ℕ) (s : ℕ) [NeZero s] (L : ℕ → ι → ℝ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool)
    (c : ι) (T e : ℕ) :=
  law_occSort_occLast E thr0 θ R K D Lv Bt lev s L ωs φ c T
    (fun tr => c ∈ members D Lv (startPools E thr0 D Lv Bt ωs e (tr e).pools))

end Pool.P0111.Tests
