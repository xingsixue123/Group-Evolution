-- evidence: other Ev.roundZero Pool.P0190.mach
import Pool.P0190.Tests

open Pool.P0001 Pool.P0050 Pool.P0190

namespace Ev

/-- The tests' one-copy instance with the copy entering at round `0` instead of `1`. -/
noncomputable abbrev par0 : Pool.P0181.Par 2 (Fin 1) := { Pool.P0190.Tests.par 0 with E := fun _ => 0 }

noncomputable abbrev mp0 : MPar 2 (Fin 1) := { Pool.P0190.Tests.mp 0 with P := par0 }

theorem nsp0 (ωs : Fin 1 → Bool) (P : ℕ → ℕ → Finset (Fin 1)) (hP : ∀ r l, (0 : Fin 1) ∉ P r l) (r l : ℕ) :
    (0 : Fin 1) ∉ Pool.P0065.startPools par0.E par0.thr0 par0.D par0.Lv par0.Bt ωs 1 P r l := by
  simp only [Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT]
  split_ifs <;> simp [hP]

/-- In P0190's machine, a copy entering at round `0` is never in the stored pool after round `0`, whatever the
coins (even with every sampling bit true); the initial pool is empty too. -/
theorem machine_never (y : Yc mp0) (b : Bool) (z : Zc mp0) :
    (0 : Fin 1) ∉ Pool.P0078.U ((mach mp0).upd 0 (mach mp0).s0 y b z).1.1 := by
  have hv : ((mach mp0).upd 0 (mach mp0).s0 y b z).1.1 = poolUpd mp0 (mach mp0).s0 y b z.2 := by
    simp only [mach]
    apply validate_poolUpd
    calc _ ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
      _ ≤ 2 := by simp
  rw [hv]
  simp only [Pool.P0078.mem_U, not_exists]
  intro k
  refine nsp0 _ _ (fun r l hc => ?_) _ _
  have hpl : ∀ r i, Pool.P0104.pl (pp mp0) ((mach mp0).s0.1.1) r i = ∅ := by
    intro r i
    show Pool.P0104.pl (pp mp0) (Pool.P0104.emptyRaw (pp mp0)) r i = ∅
    unfold Pool.P0104.pl Pool.P0104.emptyRaw; split_ifs <;> rfl
  simp only at hc
  split_ifs at hc
  · obtain ⟨i, hi⟩ := Pool.P0063.mem_mergeUpTo _ _ _ _ _ _ _ _ _ _ _ hc
    rw [hpl] at hi; simp at hi
  · rw [hpl] at hc; simp at hc

/-- In P0181's process with the same parameters and every sampling bit true, the copy is a start-pool member at
round `0`. -/
theorem process_has (ℓ : LossSeq 2) (ω : ℕ → Pool.P0181.RC par0) (φ : ℕ → ℕ → ℕ → Fin par0.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ Pool.P0095.members par0.D par0.Lv (Pool.P0181.sp par0 ℓ ω (fun _ => true) φ 0) := by
  simp [Pool.P0181.sp, Pool.P0181.pool, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
    Pool.P0065.newAtT, Pool.P0095.members, Pool.P0156.gRun]
  exact ⟨0, by norm_num, by simp⟩

/-- The machine (whose initial pool is empty and whose round-`u` update samples only copies entering at `u + 1`)
never holds a copy entering at round `0`, while P0181's process holds it at round `0` when it is sampled. -/
theorem roundZero :
    (∀ (y : Yc mp0) (b : Bool) (z : Zc mp0),
      (0 : Fin 1) ∉ Pool.P0078.U ((mach mp0).s0.1.1) ∧
      (0 : Fin 1) ∉ Pool.P0078.U ((mach mp0).upd 0 (mach mp0).s0 y b z).1.1) ∧
    (∀ (ℓ : LossSeq 2) (ω : ℕ → Pool.P0181.RC par0) (φ : ℕ → ℕ → ℕ → Fin par0.K → Fin 1 → Bool),
      (0 : Fin 1) ∈ Pool.P0095.members par0.D par0.Lv (Pool.P0181.sp par0 ℓ ω (fun _ => true) φ 0)) :=
  ⟨fun y b z => ⟨by simp [Pool.P0078.U, mach, Pool.P0104.emptyRaw], machine_never y b z⟩, process_has⟩

end Ev
