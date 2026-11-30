-- evidence: same Ev.hypI_evict_vacuous Pool.P0065.hypI_evict
import Pool.P0065.Threads

/-- The hypotheses `hE : ∀ j a, E (cstar j a) = a` of `hypI_evict` are unsatisfiable for a finite index type `ι`:
`cstar 0 : ℕ → ι` would be injective into a `Fintype`. So the theorem holds vacuously; here it is proved from that
contradiction alone, without using anything about the threaded process. -/
theorem Ev.hypI_evict_vacuous : type_of% @Pool.P0065.hypI_evict := by
  intro ι _ _ E thr0 C θ R K D Lv Bt lev hB hchain hLv hlev T hT cstar hE hthr ωs φ
  exfalso
  have hinj : Function.Injective (cstar 0) := by
    intro a b h
    have := congrArg E h
    rwa [hE, hE] at this
  exact not_injective_infinite_finite (cstar 0) hinj
