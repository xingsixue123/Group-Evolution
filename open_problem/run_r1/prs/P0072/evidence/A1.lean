-- evidence: other Ev.mergedLv_top_empty
import Pool.P0072.KMachine

open Pool.P0072

/-- With `Lv = 0` and `lev = 0`, the only level after the end-of-epoch merges is empty: the merge of level `0` into
level `1` writes to a level the machine never reads, so every copy is discarded at every epoch end. -/
theorem Ev.mergedLv_top_empty {n NE B M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ)
    (x : Raw n NE B 0) (filt : Fin (0 + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) :
    mergedLv (M := M) θ R K' (fun _ => 0) x filt a 0 = ∅ := by
  simp [mergedLv, Pool.P0052.mergeUpTo, Pool.P0052.mergeOne, capM]
