import Pool.P0207.Assemble

/-!
# Expected walk right-hand side LEVEL BY LEVEL (each level's bad count is at most its number of epoch starts)
-/

namespace Pool.P0264

open Pool.P0200
open Finset Pool.P0156 Pool.P0095 Pool.P0065 Pool.P0052 Pool.P0168 Pool.P0135 Pool.P0186 Pool.P0197

/-- At most `NE/B + 1` multiples of `B > 0` below `NE`. -/
theorem card_mult_le (NE B : ℕ) (hB : 0 < B) : ((range NE).filter (fun s => B ∣ s)).card ≤ NE / B + 1 := by
  classical
  have hsub : (range NE).filter (fun s => B ∣ s) ⊆ (range (NE / B + 1)).image (fun k => k * B) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htT, k, hk⟩ := ht
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨k, ?_, by rw [hk, mul_comm]⟩
    have : k ≤ NE / B := by rw [Nat.le_div_iff_mul_le hB]; rw [hk] at htT; nlinarith
    omega
  calc _ ≤ ((range (NE / B + 1)).image (fun k => k * B)).card := Finset.card_le_card hsub
    _ ≤ (range (NE / B + 1)).card := Finset.card_image_le
    _ = NE / B + 1 := Finset.card_range _

theorem nBadB_le_mult (NE : ℕ) (B : ℕ → ℕ) (t : ℕ → ℕ → Out) (j : ℕ) (hB : 0 < B j) :
    nBadB NE B t j ≤ NE / B j + 1 := by
  unfold nBadB
  refine le_trans (Finset.card_le_card fun s hs => ?_) (card_mult_le NE (B j) hB)
  simp only [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, hs.2.1⟩

section Walk

variable {ι : Type} [LinearOrder ι] [Fintype ι] {D : ℕ} (Lv : ℕ) (sl : Fin D → ℕ) (B : ℕ) (Bm : ℝ) (xr : Fin D → ℝ)
  (ℓr : ℕ → ι → ℝ) (E thr0 : ι → ℕ) (θ : ℝ) (R K : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ)
  {Y X : Type} [Fintype Y] (zOf : Y → Fin B → Pool.P0176.RT D sl) (ext : Y → X) (xd : X)
  (rhX : (ℕ → X) → ℕ → ι → (ℕ → ℝ) → Bool) (μ : Y → ℝ)

attribute [local instance] Pool.P0082.coinFintype

open Pool.P0176 Pool.P0082 in
/-- **Expected walk right-hand side, level by level.** As P0207's `exp_walkRHS_X`, but each level's bad count is
bounded by BOTH the expected total bad count `Kb` (P0185) and its number of epoch starts `NE/Bt j + 1`:
`E[RHS] ≤ NE·a₀ + Σ_{1≤j<D} Bt(j−1)·a j·min(Kb, NE/Bt(j−1) + 1) + c·min(Kb, NE/Bt(D−1) + 1)`. -/
theorem exp_walkRHS_lvl {NE Lt : ℕ} (hμ0 : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) (cstar : ℕ → ℕ → ι)
    (hE : ∀ j a, j < D → Bt j ∣ a → a < NE → E (cstar j a) = a) (hD : 0 < D) (hBpos : ∀ j, 0 < Bt j)
    (p : SlotC NE D Lt K × ι → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (a : ℕ → ℝ) (c Kb : ℝ) (ha : ∀ j, 0 ≤ a j) (hc0 : 0 ≤ c)
    (hcount : ∑ ω, Pool.P0048.wtv p ω * ∑ yy : Fin NE → Y, Pool.P0070.wR μ yy *
      (#{ja : Fin D × Fin NE | Bt ja.1 ∣ ja.2 ∧ ωsC E NE D Lt K ω (cstar ja.1 ja.2) = false ∧
        evict E thr0 (gChat E thr0 θ R K D Lv Bt lev (dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (lastLay sl (cstar ja.1 ja.2))
          (zE sl B zOf yy)) ∅ (forceS (ωsC E NE D Lt K ω) (cstar ja.1 ja.2)) (forceF K (φC NE D Lt K ω) (cstar ja.1 ja.2)))
          θ R K D Lv Bt lev NE cstar (ωsC E NE D Lt K ω) (φC NE D Lt K ω) ja.1 ja.2 = none} : ℝ) ≤ Kb) :
    ∑ ω, Pool.P0048.wtv p ω * ∑ yy : Fin NE → Y, Pool.P0070.wR μ yy *
      (NE * a 0 + ∑ j ∈ Finset.Ico 1 D, (Bt (j - 1) : ℝ) *
          (nBadB NE Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev (dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (sortLay sl) (zE sl B zOf yy))
            ∅ (fun c' => dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (lastLay sl c') (zE sl B zOf yy)) (fun _ => ∅) (D - 1) NE
            (ωsC E NE D Lt K ω) (φC NE D Lt K ω) (cstar r τ)) (j - 1) : ℝ) * a j +
        (nBadB NE Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev (dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (sortLay sl) (zE sl B zOf yy))
            ∅ (fun c' => dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (lastLay sl c') (zE sl B zOf yy)) (fun _ => ∅) (D - 1) NE
            (ωsC E NE D Lt K ω) (φC NE D Lt K ω) (cstar r τ)) (D - 1) : ℝ) * c) ≤
      NE * a 0 + ∑ j ∈ Finset.Ico 1 D, (Bt (j - 1) : ℝ) * a j * min Kb ((NE / Bt (j - 1) : ℕ) + 1 : ℝ)
        + c * min Kb ((NE / Bt (D - 1) : ℕ) + 1 : ℝ) := by
  classical
  have hw : ∀ ω, 0 ≤ Pool.P0048.wtv p ω := fun ω => Pool.P0048.wtv_nonneg hp0 hp1 ω
  have hwR : ∀ yy : Fin NE → Y, 0 ≤ Pool.P0070.wR μ yy := fun yy => Pool.P0200.wR_nonneg_μ μ hμ0 yy
  have hsw : ∑ ω, Pool.P0048.wtv p ω = 1 := Pool.P0048.sum_wtv p
  have hsR : ∑ yy : Fin NE → Y, Pool.P0070.wR μ yy = 1 := Pool.P0097.sum_wR _ hμ1 NE
  -- the expectation operator
  set Ex : ((SlotC NE D Lt K × ι → Bool) → (Fin NE → Y) → ℝ) → ℝ := fun F =>
    ∑ ω, Pool.P0048.wtv p ω * ∑ yy : Fin NE → Y, Pool.P0070.wR μ yy * F ω yy with hEx
  have Ex_mono : ∀ F G : (SlotC NE D Lt K × ι → Bool) → (Fin NE → Y) → ℝ, (∀ ω yy, F ω yy ≤ G ω yy) → Ex F ≤ Ex G :=
    fun F G h => Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun yy _ => mul_le_mul_of_nonneg_left (h ω yy) (hwR yy)) (hw ω)
  have Ex_const : ∀ r : ℝ, Ex (fun _ _ => r) = r := by
    intro r
    show ∑ ω, Pool.P0048.wtv p ω * ∑ yy : Fin NE → Y, Pool.P0070.wR μ yy * r = r
    rw [Finset.sum_congr rfl fun ω _ => by rw [← Finset.sum_mul, hsR, one_mul], ← Finset.sum_mul, hsw, one_mul]
  have Ex_add : ∀ F G : (SlotC NE D Lt K × ι → Bool) → (Fin NE → Y) → ℝ,
      Ex (fun ω yy => F ω yy + G ω yy) = Ex F + Ex G := by
    intro F G; simp only [hEx, mul_add, Finset.sum_add_distrib]
  have Ex_smul : ∀ (r : ℝ) (F : (SlotC NE D Lt K × ι → Bool) → (Fin NE → Y) → ℝ),
      Ex (fun ω yy => r * F ω yy) = r * Ex F := by
    intro r F; simp only [hEx, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun yy _ => ?_
    ring
  have Ex_sum : ∀ (S : Finset ℕ) (F : ℕ → (SlotC NE D Lt K × ι → Bool) → (Fin NE → Y) → ℝ),
      Ex (fun ω yy => ∑ j ∈ S, F j ω yy) = ∑ j ∈ S, Ex (F j) := by
    intro S F
    induction S using Finset.induction_on with
    | empty => simpa using Ex_const 0
    | insert k S hk ih =>
      simp only [Finset.sum_insert hk]
      rw [Ex_add (fun ω yy => F k ω yy) (fun ω yy => ∑ j ∈ S, F j ω yy), ih]
  -- per-level bad counts
  set X : ℕ → (SlotC NE D Lt K × ι → Bool) → (Fin NE → Y) → ℝ := fun j ω yy =>
    (nBadB NE Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev (dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (sortLay sl) (zE sl B zOf yy))
      ∅ (fun c' => dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (lastLay sl c') (zE sl B zOf yy)) (fun _ => ∅) (D - 1) NE
      (ωsC E NE D Lt K ω) (φC NE D Lt K ω) (cstar r τ)) j : ℝ) with hX
  set CNT : (SlotC NE D Lt K × ι → Bool) → (Fin NE → Y) → ℝ := fun ω yy =>
    (#{ja : Fin D × Fin NE | Bt ja.1 ∣ ja.2 ∧ ωsC E NE D Lt K ω (cstar ja.1 ja.2) = false ∧
        evict E thr0 (gChat E thr0 θ R K D Lv Bt lev (dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (lastLay sl (cstar ja.1 ja.2))
          (zE sl B zOf yy)) ∅ (forceS (ωsC E NE D Lt K ω) (cstar ja.1 ja.2)) (forceF K (φC NE D Lt K ω) (cstar ja.1 ja.2)))
          θ R K D Lv Bt lev NE cstar (ωsC E NE D Lt K ω) (φC NE D Lt K ω) ja.1 ja.2 = none} : ℝ) with hCNT
  have hX0 : ∀ j ω yy, 0 ≤ X j ω yy := fun j ω yy => Nat.cast_nonneg _
  have hXcnt : ∀ j, j < D → ∀ ω yy, X j ω yy ≤ CNT ω yy := by
    intro j hjD ω yy
    have hle : ∑ j ∈ Finset.range D, X j ω yy ≤ CNT ω yy := by
      have hsum := sum_card_filter_eq (D := D) NE (fun j a => Bt j ∣ a ∧ ωsC E NE D Lt K ω (cstar j a) = false ∧
        evict E thr0 (gChat E thr0 θ R K D Lv Bt lev (dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (lastLay sl (cstar j a))
          (zE sl B zOf yy)) ∅ (forceS (ωsC E NE D Lt K ω) (cstar j a)) (forceF K (φC NE D Lt K ω) (cstar j a)))
          θ R K D Lv Bt lev NE cstar (ωsC E NE D Lt K ω) (φC NE D Lt K ω) j a = none)
      refine (Finset.sum_le_sum fun j hj => ?_).trans (le_of_eq (hsum.trans ?_))
      · have := nBadB_le (E := E) (thr0 := thr0) (θ := θ) (R := R) (K := K) (Lv := Lv) (lev := lev)
          (upd := dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (sortLay sl) (zE sl B zOf yy)) (aux0 := ∅)
          (U := fun c' => dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (lastLay sl c') (zE sl B zOf yy)) (A0 := fun _ => ∅)
          (T := NE) (ωs := ωsC E NE D Lt K ω) (φ := φC NE D Lt K ω) cstar hE (Finset.mem_range.1 hj)
        refine Nat.cast_le.mpr (this.trans_eq ?_)
        congr 1; ext a; simp only [Finset.mem_filter]
      · rw [hCNT]
        beta_reduce
        congr 2; ext ja; simp only [Finset.mem_filter]
    exact le_trans (Finset.single_le_sum (fun k _ => hX0 k ω yy) (Finset.mem_range.2 hjD)) hle
  have hXdet : ∀ j ω yy, X j ω yy ≤ ((NE / Bt j : ℕ) + 1 : ℝ) := by
    intro j ω yy
    have := nBadB_le_mult NE Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev (dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (sortLay sl) (zE sl B zOf yy))
      ∅ (fun c' => dzUpd D Lv sl B Bm xr ℓr (rhX (extE ext xd yy)) (lastLay sl c') (zE sl B zOf yy)) (fun _ => ∅) (D - 1) NE
      (ωsC E NE D Lt K ω) (φC NE D Lt K ω) (cstar r τ)) j (hBpos j)
    exact (Nat.cast_le.mpr this).trans_eq (by push_cast; ring)
  have hEX : ∀ j, j < D → Ex (X j) ≤ min Kb ((NE / Bt j : ℕ) + 1 : ℝ) := by
    intro j hj
    refine le_min ((Ex_mono _ _ (hXcnt j hj)).trans hcount) ?_
    have := Ex_mono _ (fun _ _ => ((NE / Bt j : ℕ) + 1 : ℝ)) (hXdet j)
    rwa [Ex_const] at this
  -- assemble
  show Ex (fun ω yy => NE * a 0 + ∑ j ∈ Finset.Ico 1 D, (Bt (j - 1) : ℝ) * X (j - 1) ω yy * a j + X (D - 1) ω yy * c) ≤ _
  have e : Ex (fun ω yy => NE * a 0 + ∑ j ∈ Finset.Ico 1 D, (Bt (j - 1) : ℝ) * X (j - 1) ω yy * a j + X (D - 1) ω yy * c)
      = NE * a 0 + ∑ j ∈ Finset.Ico 1 D, ((Bt (j - 1) : ℝ) * a j) * Ex (X (j - 1)) + c * Ex (X (D - 1)) := by
    rw [Ex_add, Ex_add, Ex_const, Ex_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Ex_smul]; congr 1; funext ω yy; ring
    · rw [← Ex_smul]; congr 1; funext ω yy; ring
  rw [e]
  have h1 : ∑ j ∈ Finset.Ico 1 D, ((Bt (j - 1) : ℝ) * a j) * Ex (X (j - 1)) ≤
      ∑ j ∈ Finset.Ico 1 D, (Bt (j - 1) : ℝ) * a j * min Kb ((NE / Bt (j - 1) : ℕ) + 1 : ℝ) :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hEX (j - 1) (by simp at hj; omega))
      (mul_nonneg (Nat.cast_nonneg _) (ha j))
  have h2 : c * Ex (X (D - 1)) ≤ c * min Kb ((NE / Bt (D - 1) : ℕ) + 1 : ℝ) :=
    mul_le_mul_of_nonneg_left (hEX (D - 1) (by omega)) hc0
  linarith

end Walk

end Pool.P0264
