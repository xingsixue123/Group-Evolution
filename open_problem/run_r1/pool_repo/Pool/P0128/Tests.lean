import Pool.P0128.Corr
import Pool.P0104.Tests
import Pool.P0113.Tests

/-! Tests for P0128, on P0104's instance `prmEx` (`Ns = 3`). -/

namespace Pool.P0128.Tests

open Pool.P0104 Pool.P0104.Tests

local instance : NeZero prmEx.Ns := ⟨by decide⟩

/-- The wrapper on `prmEx` is play-blind. -/
example : Pool.P0027.PlayBlind (fom prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)).toQ :=
  playBlind_fom prmEx _ _

/-- Its memory: P0104's bound plus `log₂ 3`. -/
example : (fom prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)).toQ.memBits ≤
    prmEx.Ns * Real.logb 2 (Fintype.card (Fin 4) * 2 ^ (prmEx.Lt + 1) * prmEx.HB + 1) +
      (prmEx.Ns * prmEx.Ns : ℕ) * Real.logb 2 (prmEx.TT + 1) + Real.logb 2 prmEx.Ns :=
  memBits_fom_le prmEx _ _

/-- The slot law is uniform and independent of the K-query coin: weight `bernWt / 3`. -/
example (zy : Zw prmEx) : (fomν prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) zy).toReal =
    Pool.P0051.bernWt (qd (pv prmEx) (1 / 2) (1 / 4)) zy.1 / 3 := by
  rw [fomν_apply]; rfl

/-- **Negative control: an empty observed slot credits no copy** (no copy's virtual arm equals that slot's virtual
query). -/
example (x : Raw (pv prmEx)) (y : Fin prmEx.Ns) (hy : Pool.P0095.occSort prmEx.Ns (Pool.P0078.U x) y = none)
    (c : Fin 4) : varm c ≠ qry (pv prmEx) x y := fun h => by
  rw [varm_eq_qry_iff] at h; rw [h] at hy; exact Option.some_ne_none _ hy

/-- Distinct copies have distinct virtual arms, none of them `0`. -/
example : varm (0 : Fin 4) ≠ varm 1 ∧ varm (2 : Fin 4) ≠ 0 :=
  ⟨fun h => absurd (varm_inj h) (by decide), varm_ne_zero 2⟩

/-! ### Non-vacuity of `ident` / `ident_machine` (P0113's regime and the fit condition are jointly satisfiable) -/

/-- P0113's regime `Hyp prmEx 4` transfers to the virtual-arm parameters. -/
lemma hyp_pv_example : Pool.P0113.Hyp (pv prmEx) 4 := hyp_pv prmEx Pool.P0113.Tests.hyp_example

/-- The coin path with all K-query coins `false` (no copy is ever sampled) and slot `0` every day. -/
noncomputable def zwF : ℕ → Zw prmEx := fun _ => (fun _ => false, 0)

lemma SP_allFalse_pv (ℓs : Pool.P0001.LossSeq (Fintype.card (Fin 4) + 1)) (a r ℓ : ℕ) :
    Pool.P0113.SP (pv prmEx) ℓs (fun _ _ => false) a r ℓ = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false]
  intro hc
  have h1 := Pool.P0083.mem_startPools_sampled (pv prmEx).E (pv prmEx).thr0 (pv prmEx).D (pv prmEx).Lv
    (pv prmEx).Bt (Pool.P0113.ωsT (pv prmEx) (fun _ _ => false)) a _
    (Pool.P0083.mem_tpools_sampled (pv prmEx).E (pv prmEx).thr0 (pv prmEx).θ (pv prmEx).R (pv prmEx).K
      (pv prmEx).D (pv prmEx).Lv (pv prmEx).Bt (pv prmEx).lev (Pool.P0061.cumL (Pool.P0113.cuT (pv prmEx) ℓs)) _
      (Pool.P0113.φT (pv prmEx) (fun _ _ => false)) a) r ℓ c hc
  simp [Pool.P0113.ωsT] at h1

/-- The fit condition holds at every unit on that path (for every real loss sequence `ℓ`). -/
lemma fit_zwF (ℓ : Pool.P0001.LossSeq 2) (a : ℕ) :
    Fit prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) ℓ zwF a := by
  intro a' _
  have : mkP (pv prmEx) (Pool.P0113.SP (pv prmEx)
      (ℓv prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) ℓ zwF) (zzOf prmEx zwF) a') =
      fun _ => ∅ := by
    funext k; simp only [mkP]; exact SP_allFalse_pv _ _ _ _
  rw [this, show (Finset.univ.biUnion fun _ => (∅ : Finset (Fin 4))) = ∅ by ext; simp]
  simp

/-- **`ident_machine` instantiated** at unit `3 < 4` on that path: all hypotheses are discharged. -/
example (ℓ : Pool.P0001.LossSeq 2) :
    Pool.P0113.Inv (pv prmEx) (ℓv prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) ℓ zwF)
      (zzOf prmEx zwF) 3 (runW prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) ℓ zwF 4).1.1 :=
  (ident_machine prmEx _ _ ℓ zwF hyp_pv_example 3 (by norm_num) (fit_zwF ℓ 3)).1

/-- **`ident` instantiated** at unit `4 ≤ 4`: the FO process's estimates are `Ns ·` the virtual cumulative losses. -/
example (ℓ : Pool.P0001.LossSeq 2) (x : Fin 4) :
    (FR prmEx ℓ zwF 4).est x 4 = prmEx.Ns * Pool.P0061.cumL
      (Pool.P0113.cuT (pv prmEx) (ℓv prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) ℓ zwF)) x 4 :=
  (ident prmEx _ _ ℓ zwF hyp_pv_example 4 le_rfl (fun a' _ => fit_zwF ℓ a')).2 x 4 le_rfl

end Pool.P0128.Tests
