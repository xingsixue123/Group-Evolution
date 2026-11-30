import Pool.P0113.Corr
import Pool.P0104.Tests
import Pool.P0083.Congr

/-!
# Tests for the correspondence

On P0104's concrete instance `prmEx` (copy type `Fin 4`, two threads, `Ns = 3`, `L = 2`, `TT = NN = 4`, `MM = 20`):

* `hyp_example` (positive control): the regime `Hyp prmEx 4` holds.
* `not_hyp_five` (negative control): `Hyp prmEx 5` fails (`5 > 2^L`), so the horizon constraint is real.
* `SP_allFalse`: on the all-`false` coin path no copy is ever sampled, so every ideal start pool is empty.
* `inv_allFalse` (non-vacuity of `run_inv`): its capacity hypothesis then holds, and the machine's state satisfies
  the invariant at every unit `a < 4` of that path.
-/

namespace Pool.P0113.Tests

open Pool.P0104 Pool.P0104.Tests Pool.P0113

lemma hyp_example : Hyp prmEx 4 where
  hD := by decide
  hLv := by decide
  hlev _ _ := by show 0 + 1 < 2; norm_num
  hL := by decide
  hTT := le_rfl
  hNN := le_rfl
  hMM := by show ((4 : ℕ) : ℝ) * ((1 / 2 : ℝ) * 1 / (1 / 8) + 1 / 2) ≤ ((20 : ℕ) : ℝ); norm_num
  hη := by show (0 : ℝ) ≤ 1 / 2; norm_num
  hδ := by show (0 : ℝ) < 1 / 8; norm_num

lemma not_hyp_five : ¬ Hyp prmEx 5 := fun h => absurd h.hL (by decide)

lemma SP_allFalse (ℓs : Pool.P0001.LossSeq 2) (a r ℓ : ℕ) :
    SP prmEx ℓs (fun _ _ => false) a r ℓ = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false]
  intro hc
  have h1 := Pool.P0083.mem_startPools_sampled prmEx.E prmEx.thr0 prmEx.D prmEx.Lv prmEx.Bt
    (ωsT prmEx (fun _ _ => false)) a _
    (Pool.P0083.mem_tpools_sampled prmEx.E prmEx.thr0 prmEx.θ prmEx.R prmEx.K prmEx.D prmEx.Lv prmEx.Bt
      prmEx.lev (Pool.P0061.cumL (cuT prmEx ℓs)) _ (φT prmEx (fun _ _ => false)) a) r ℓ c hc
  simp [ωsT] at h1

lemma inv_allFalse (ℓs : Pool.P0001.LossSeq 2) (a : ℕ) (ha : a < 4) :
    Inv prmEx ℓs (fun _ _ => false) a
      (runZ prmEx ℓs (fun _ _ => false) (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) (a + 1)).1 :=
  run_inv (by norm_num) (by norm_num) hyp_example a ha (fun a' _ => by
    have : mkP prmEx (SP prmEx ℓs (fun _ _ => false) a') = fun _ => ∅ := by
      funext k; simp [mkP, SP_allFalse]
    rw [this]
    rw [show (Finset.univ.biUnion fun _ => (∅ : Finset (Fin 4))) = ∅ by ext; simp]
    simp)

end Pool.P0113.Tests
