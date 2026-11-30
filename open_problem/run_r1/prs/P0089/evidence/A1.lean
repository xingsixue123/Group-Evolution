-- evidence: other Ev.unaligned_awake
import Pool.P0089.Hedge

open Pool.P0089

/-- `Spec` contains non-dyadic (unaligned) blocks: with `L = 2`, the specialist of block level `1`
(length `2`) starting at `1` (not a multiple of `2`) is awake at `t = 2`; at level `l` every one of the
`2^l` blocks `[a, a + 2^l)` containing `t` gives an awake specialist, so ~`2^(L+1)` specialists per
present copy are awake at once. -/
theorem Ev.unaligned_awake :
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((1 : Fin 3), (1 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((1 : Fin 3), (2 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((2 : Fin 3), (0 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((2 : Fin 3), (1 : Fin 4))) = true ∧
    specAw (ι₀ := Fin 1) (L := 2) (fun _ _ => True) 2 ((0 : Fin 1), ((2 : Fin 3), (2 : Fin 4))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [specAw] <;> decide
