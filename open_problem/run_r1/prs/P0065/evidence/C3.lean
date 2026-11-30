-- evidence: same Ev.hypI_evict_vacuous Pool.P0065.hypI_evict
import Pool.P0065.Threads

/-- `hypI_evict` holds vacuously: `hE : ∀ j a, E (cstar j a) = a` cannot hold for a finite `ι`
(the range of `E` is finite), so the hypotheses are contradictory. -/
theorem Ev.hypI_evict_vacuous : type_of% @Pool.P0065.hypI_evict := by
  intro ι _ _ E thr0 C θ R K D Lv Bt lev hB hchain hLv hlev T hT cstar hE hthr ωs φ
  exfalso
  classical
  set M := Finset.univ.sup E with hM
  have h1 : E (cstar 0 (M + 1)) ≤ M := Finset.le_sup (Finset.mem_univ _)
  rw [hE] at h1
  omega
