-- evidence: other Ev.notIff
import Pool.P0178.ThreadLay

/-- Members that do NOT fit (one member needing 2 of 1 slots) whose entry-order and copy-last layouts are still
multi-compatible: the title's "exactly when the members fit" fails in the converse direction. -/
theorem Ev.notIff :
    ¬ Pool.P0178.MFits 1 (fun _ _ => 2) 0 ({0} : Finset (Fin 1)) ∧
      Pool.P0163.MCompat (Pool.P0178.mSort 1 (fun _ _ => 2) 0 ({0} : Finset (Fin 1)))
        (Pool.P0178.mLast 1 (fun _ _ => 2) 0 0 ({0} : Finset (Fin 1))) := by
  refine ⟨by unfold Pool.P0178.MFits; decide, ?_⟩
  have h : Pool.P0178.mLast 1 (fun _ _ => 2) 0 0 ({0} : Finset (Fin 1)) =
      Pool.P0178.mSort 1 (fun _ _ => 2) 0 ({0} : Finset (Fin 1)) := by
    unfold Pool.P0178.mLast Pool.P0178.mSort Pool.P0105.lastList
    congr 1
    rw [show ({0} : Finset (Fin 1)).erase 0 = ∅ by decide, Finset.sort_empty, if_pos (by decide)]
    rw [Finset.sort_singleton]; rfl
  rw [h]; intro o; rfl
