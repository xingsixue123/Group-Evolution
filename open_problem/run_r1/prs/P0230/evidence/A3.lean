-- evidence: other Ev.twoStep Pool.P0230.inv_upd
import Pool.P0230.Corr

open Pool.P0230 Pool.P0212

/-- Two chained exploitation rounds (same active set) keep `Inv` and `Rel`: `HentV` at `k = 1` is discharged
because every expert of `Pk V` was already present at learner time `0`. -/
theorem Ev.twoStep (V : Finset (Fin 1)) (d : Fin 1) (ch ch' : Option (Fin 1)) (bit bit' : Bool) :
    let σ1 := Pool.P0225.updAG 1 1 1 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8)) (s0A : AState (Fin 1)) V d ch bit
    let τ1 := updT 1 (1 / 8) 1 1 1 1 (1 / 4) t0 V ch bit
    Inv 1 (1 / 8) 1 1 (Pool.P0225.updAG 1 1 1 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8)) σ1 V d ch' bit') := by
  intro σ1 τ1
  have hI : Inv 1 (1 / 8) 1 1 σ1 := inv_upd one_pos inv_s0A rel_s0A (fun u hu => by simp [s0A] at hu) (by simp [s0A])
  have hR : Rel 1 (1 / 8) 1 1 σ1 τ1 := rel_upd one_pos inv_s0A rel_s0A (fun u hu => by simp [s0A] at hu) (by simp [s0A])
  have hk : σ1.k = 1 := rfl
  have hV : HentV σ1 V := by
    intro u hu f hf hfu
    have hu0 : u = 0 := by rw [hk] at hu; omega
    subst hu0
    exact absurd (by rw [show (0 : ℕ) = (s0A : AState (Fin 1)).k from rfl, prH_upd_k]; exact hf) hfu
  exact inv_upd one_pos hI hR hV (by rw [hk]; norm_num)
