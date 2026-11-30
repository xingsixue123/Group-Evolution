-- evidence: same Ev.hypI_vacuous Pool.P0065.hypI_evict
import Pool.P0065.Threads

open Pool.P0065

/-- With `ι` finite, `∀ a, E (cstar 0 a) = a` is impossible (it makes `a ↦ cstar 0 a` injective
from `ℕ` into a finite type), so `hypI_evict` holds vacuously. -/
theorem Ev.hypI_vacuous : type_of% @Pool.P0065.hypI_evict := by
  intro ι _ _ E thr0 C θ R K D Lv Bt lev _ _ _ _ T _ cstar hE _ _ _
  exfalso
  have hinj : Function.Injective (fun a : ℕ => cstar 0 a) := by
    intro a b h
    have := congrArg E h
    simp only [hE] at this
    exact this
  exact not_injective_infinite_finite _ hinj
