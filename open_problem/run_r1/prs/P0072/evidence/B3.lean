-- evidence: other Ev.mergedLv_top_empty
import Pool.P0072.KMachine

open Pool.P0072

/-- When the merge schedule reaches the top level (`lev a = Lv`), the last merge moves the merged copies to
level `Lv + 1`, which `mergedLv` does not read: the top level comes out empty and the merged copies are
discarded. In particular, with `Lv = 0` and `lev = 0`, every epoch end empties the whole pool. -/
theorem Ev.mergedLv_top_empty {n NE B Lv M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ) (lev : ℕ → ℕ)
    (x : Raw n NE B Lv) (filt : Fin (Lv + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) (h : lev a = Lv) :
    mergedLv (M := M) θ R K' lev x filt a (Fin.last Lv) = ∅ := by
  unfold mergedLv
  rw [h]
  have : Pool.P0052.mergeUpTo Ep (Cdat x) θ R K' (φM filt) a Lv (toN x.1) (Fin.last Lv : ℕ) = ∅ := by
    simp only [Fin.val_last]
    cases Lv with
    | zero => simp [Pool.P0052.mergeUpTo, Pool.P0052.mergeOne]
    | succ m => simp [Pool.P0052.mergeUpTo, Pool.P0052.mergeOne]
  rw [this]
  simp [capM]

/-- The whole pool is emptied at every epoch end when there is a single level. -/
theorem Ev.single_level_empty {n NE B M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ)
    (x : Raw n NE B 0) (filt : Fin (0 + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) (ℓ : Fin (0 + 1)) :
    mergedLv (M := M) θ R K' (fun _ => 0) x filt a ℓ = ∅ := by
  have hℓ : ℓ = Fin.last 0 := Fin.ext (by omega)
  rw [hℓ]
  exact Ev.mergedLv_top_empty θ R K' (fun _ => 0) x filt a rfl
