import Pool.P0176.DZProc

namespace Pool.P0176.Tests

open Pool.P0095 Pool.P0065 Pool.P0156 Pool.P0176

/-- Importance weighting: a round of thread `0` (rate `1/2`) observing copy `0` with loss `1` adds `2`. -/
example : dzIncO 1 1 0 (fun _ => (1 : ℝ) / 2) (fun _ _ => (1 : ℝ)) 0 (∅ : Finset (Fin 2))
    (fun _ => some (0, 0)) 0 = 2 := by
  simp [dzIncO, dzC]

/-- A copy that is not observed gains nothing. -/
example : dzIncO 1 1 0 (fun _ => (1 : ℝ) / 2) (fun _ _ => (1 : ℝ)) 0 (∅ : Finset (Fin 2))
    (fun _ => some (0, 0)) 1 = 0 := by
  simp [dzIncO, dzC]

/-- A retired copy gains the fake increment `Bm` whatever is observed. -/
example (o : Fin 1 → Option (Fin 1 × Fin 2)) : dzIncO 1 1 5 (fun _ => (1 : ℝ) / 2) (fun _ _ => (1 : ℝ)) 0
    ({0} : Finset (Fin 2)) o 0 = 5 := by
  simp [dzIncO]

/-- Permuting a thread's slots does not change the round weights. -/
example (τ : (j : Fin 2) → Equiv.Perm (Fin 3)) (r : RT 2 (fun _ => 3)) :
    wRT (fun _ => 3) (fun j => if j = 0 then (1 : ℝ) / 4 else 1 / 8) (1 / 4) (permRT (fun _ => 3) τ r) =
      wRT (fun _ => 3) (fun j => if j = 0 then (1 : ℝ) / 4 else 1 / 8) (1 / 4) r :=
  wRT_perm _ _ _ τ r

/-- The capped entry-order and copy-last layouts of a thread are compatible (P0111's `compat_cap`). -/
example (c : Fin 3) (V : Finset (Fin 3)) :
    Pool.P0070.Compat (capLay (fun _ : Fin 2 => 2) (lastLay (fun _ => 2) c) 1 V)
      (capLay (fun _ : Fin 2 => 2) (sortLay (fun _ => 2)) 1 V) :=
  Pool.P0111.compat_cap 2 c V

end Pool.P0176.Tests
