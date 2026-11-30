import Pool.P0259.LevelSplit
import Pool.P0250.WalkParam

/-!
# Bridge: P0250's walk weight averaged over the arrays, via P0259's per-level split
-/

namespace Pool.P0271

open Finset

section Congr

variable {ι : Type} [LinearOrder ι] [Fintype ι] {E : ι → ℕ} {thr0 : ι → ℕ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}

/-- A first-hit time read through `Nat.find` depends only on the predicate (any decidability instances). -/
theorem find_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] [Decidable (∃ y, p y)]
    [Decidable (∃ y, q y)] (h : ∀ y, p y ↔ q y) :
    (if hx : ∃ y, p y then some (Nat.find hx) else none) =
      (if hx : ∃ y, q y then some (Nat.find hx) else none) := by
  by_cases hx : ∃ y, p y
  · have hy : ∃ y, q y := let ⟨y, hy⟩ := hx; ⟨y, (h y).1 hy⟩
    rw [dif_pos hx, dif_pos hy, Nat.find_congr' (fun {n} => h n)]
  · have hy : ¬ ∃ y, q y := fun ⟨y, hy⟩ => hx ⟨y, (h y).2 hy⟩
    rw [dif_neg hx, dif_neg hy]

/-- **Congruence of P0186's mixed outcomes**: they read the actual run and the forced runs only at units `≤ T`. -/
theorem outMix_congr
    {upd upd' : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
    {U U' : ι → ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {A : ι → Finset ι}
    {jmax T : ℕ} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} (c : ι)
    (h1 : ∀ y ≤ T, Pool.P0156.gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ y =
      Pool.P0156.gRun E thr0 θ R K D Lv Bt lev upd' aux0 ωs φ y)
    (h2 : ∀ y ≤ T, Pool.P0168.fRun E thr0 θ R K D Lv Bt lev (U c) (A c) ωs φ c y =
      Pool.P0168.fRun E thr0 θ R K D Lv Bt lev (U' c) (A c) ωs φ c y) :
    Pool.P0186.outMix E thr0 θ R K D Lv Bt lev upd aux0 U A jmax T ωs φ c =
      Pool.P0186.outMix E thr0 θ R K D Lv Bt lev upd' aux0 U' A jmax T ωs φ c := by
  classical
  have hRet : Pool.P0186.aRet E thr0 θ R K D Lv Bt lev upd aux0 T ωs φ c =
      Pool.P0186.aRet E thr0 θ R K D Lv Bt lev upd' aux0 T ωs φ c := by
    unfold Pool.P0186.aRet
    refine find_congr fun y => ?_
    constructor
    · rintro ⟨a, b, d⟩; exact ⟨a, b, h1 y b ▸ d⟩
    · rintro ⟨a, b, d⟩; exact ⟨a, b, (h1 y b).symm ▸ d⟩
  have hRem : Pool.P0186.aRem E thr0 θ R K D Lv Bt lev upd aux0 T ωs φ c =
      Pool.P0186.aRem E thr0 θ R K D Lv Bt lev upd' aux0 T ωs φ c := by
    unfold Pool.P0186.aRem
    refine find_congr fun y => ?_
    constructor
    · rintro ⟨a, b, d⟩; exact ⟨a, b, h1 y b ▸ d⟩
    · rintro ⟨a, b, d⟩; exact ⟨a, b, (h1 y b).symm ▸ d⟩
  have hretT : Pool.P0168.retT E thr0 θ R K D Lv Bt lev (U c) (A c) T ωs φ c =
      Pool.P0168.retT E thr0 θ R K D Lv Bt lev (U' c) (A c) T ωs φ c := by
    unfold Pool.P0168.retT
    refine find_congr fun y => ?_
    constructor
    · rintro ⟨a, b, d⟩; exact ⟨a, b, h2 y b ▸ d⟩
    · rintro ⟨a, b, d⟩; exact ⟨a, b, (h2 y b).symm ▸ d⟩
  have hremT : Pool.P0168.remT E thr0 θ R K D Lv Bt lev (U c) (A c) T ωs φ c =
      Pool.P0168.remT E thr0 θ R K D Lv Bt lev (U' c) (A c) T ωs φ c := by
    unfold Pool.P0168.remT
    refine find_congr fun y => ?_
    constructor
    · rintro ⟨a, b, d⟩; exact ⟨a, b, h2 y b ▸ d⟩
    · rintro ⟨a, b, d⟩; exact ⟨a, b, (h2 y b).symm ▸ d⟩
  unfold Pool.P0186.outMix Pool.P0186.outA Pool.P0168.outZ
  rw [hRet, hRem, hretT, hremT]

end Congr


section Bridge

open Pool.P0194 Pool.P0001 Pool.P0176

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ)
  (ρG : Pool.P0212.AState ι → Finset ι → Option ι → Bool → ℝ) (ℓ : LossSeq n)

local notation "QQ" => Pool.P0225.withAlgG P η L N G γ wE ρG

attribute [local instance] Pool.P0082.coinFintype

/-- **Bridge** (P0250's `nbad` ↔ P0259's `nbR`). For P0194's process with the entry-order layout and the schedule
`levTh Ld`, on the coin path that extends a prefix `yy : Fin T → RC` by `rc0` and with the sampling/filter bits of an
array `arr`, P0250's count of bad epoch starts of thread `j` (read from P0242's run, rule `rhD`, slot coins `zc`)
equals P0259's `nbR` (rule `rhXR` of the prefix's external history, slot coins `zE`). -/
theorem nbad_eq_nbR (Ld Lt T : ℕ) (hlay : (QQ).lay = sortLay (QQ).sl) (hlev : (QQ).lev = Pool.P0085.levTh Ld (QQ).Bt)
    (rc0 : RC (QQ)) (yy : Fin T → RC (QQ)) (arr : Pool.P0082.SlotC T (QQ).D Lt (QQ).K × ι → Bool)
    (cstar : ℕ → ℕ → ι) (j : ℕ) :
    Pool.P0250.nbad P η L N G γ wE ρG ℓ (Pool.P0210.extR (QQ) rc0 yy) (Pool.P0082.ωsC (QQ).E T (QQ).D Lt (QQ).K arr)
        (Pool.P0082.φC T (QQ).D Lt (QQ).K arr) T cstar j =
      (Pool.P0259.nbR (QQ) ℓ Ld T Lt cstar arr yy j : ℝ) := by
  have hext : Pool.P0210.extR (QQ) rc0 yy = Pool.P0207.extω (QQ) rc0 yy := rfl
  unfold Pool.P0250.nbad Pool.P0259.nbR
  rw [hext]
  congr 2
  funext τ r
  rw [← hlay, ← hlev]
  refine outMix_congr _ (fun y hy => ?_) (fun y hy => ?_)
  · exact Pool.P0207.dzRun_eq (QQ) ℓ _ _ rc0 yy (QQ).lay y hy
  · exact Pool.P0207.dzRun_eq (QQ) ℓ _ _ rc0 yy (lastLay (QQ).sl (cstar r τ)) y hy

end Bridge


section Weights

/-- The level weights of P0250's family in P0186/P0259's form: `a 0 = 0`, `a j = ρ(A + B√Bt_j)/Bt_{j−1}`. -/
noncomputable def aW (A B ρ : ℝ) (Bt : ℕ → ℕ) : ℕ → ℝ :=
  fun j => if j = 0 then 0 else ρ * (A + B * √(Bt j : ℝ)) / (Bt (j - 1) : ℝ)

theorem aW_nonneg {A B ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (Bt : ℕ → ℕ) (j : ℕ) : 0 ≤ aW A B ρ Bt j := by
  unfold aW; split_ifs
  · exact le_rfl
  · have : 0 ≤ (Bt (j - 1) : ℝ) := Nat.cast_nonneg _
    positivity

theorem Bt_mul_aW {A B ρ : ℝ} {Bt : ℕ → ℕ} (hBt : ∀ i, 0 < Bt i) {j : ℕ} (hj : j ≠ 0) :
    (Bt (j - 1) : ℝ) * aW A B ρ Bt j = ρ * (A + B * √(Bt j : ℝ)) := by
  have : (Bt (j - 1) : ℝ) ≠ 0 := by exact_mod_cast (hBt (j - 1)).ne'
  simp only [aW, hj, if_false]
  field_simp

/-- P0250's per-thread weight `walkW` is P0259's `walkRHS` with the weights `aW` and `c = ccP` (any `NE`). -/
theorem walkW_eq_walkRHS {A B ρ : ℝ} {Bt : ℕ → ℕ} (hBt : ∀ i, 0 < Bt i) (NE D : ℕ) (nb : ℕ → ℕ) :
    Pool.P0250.walkW A B Bt D ρ (fun j => (nb j : ℝ)) =
      Pool.P0259.walkRHS NE D Bt nb (aW A B ρ Bt) (Pool.P0250.ccP A B Bt D) := by
  unfold Pool.P0250.walkW Pool.P0259.walkRHS
  have h0 : aW A B ρ Bt 0 = 0 := by simp [aW]
  rw [h0, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
  show ρ * (A + B * √(Bt j : ℝ)) * (nb (j - 1) : ℝ) = (Bt (j - 1) : ℝ) * (nb (j - 1) : ℝ) * aW A B ρ Bt j
  rw [show (Bt (j - 1) : ℝ) * (nb (j - 1) : ℝ) * aW A B ρ Bt j =
    ((Bt (j - 1) : ℝ) * aW A B ρ Bt j) * (nb (j - 1) : ℝ) by ring, Bt_mul_aW hBt hj0]
  ring

end Weights

section Average

open Pool.P0194 Pool.P0001 Pool.P0176 Pool.P0048 Pool.P0065 Pool.P0050

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ)
  (ρG : Pool.P0212.AState ι → Finset ι → Option ι → Bool → ℝ) (ℓ : LossSeq n)

local notation "QQ" => Pool.P0225.withAlgG P η L N G γ wE ρG

attribute [local instance] Pool.P0082.coinFintype

open Classical in
/-- **P0250's walk term averaged over the sampling/filter arrays, per level** (P0250 leaves `E_arr` of it open).
For P0194's process with the entry-order layout and the schedule `levTh Ld`, with P0259's split at the levels `cz`:
`E_arr E_T[walkW(A, B, ρ; nbad)] ≤ Σ_{1≤j<D, cz j} (T + Bt_{j−1})·ρ(A + B√Bt_j)/Bt_{j−1} + M·(P0207's closed count)`,
where only the levels `¬ cz j` need `ρ(A + B√Bt_j) ≤ M`, and `A + B√Bt_{D−1} ≤ M`. -/
theorem exp_walkW_split (hlay : (QQ).lay = sortLay (QQ).sl) {Ld Lt T : ℕ}
    (hlev : (QQ).lev = Pool.P0085.levTh Ld (QQ).Bt) (rc0 : RC (QQ))
    (hL : (QQ).IsLaw) (hN : 0 < (QQ).N) (hB : BtHyp (QQ).D (QQ).Bt)
    (hLv2 : Ld + 2 ≤ (QQ).Lv) (hLt : Ld ≤ Lt)
    (cstar : ℕ → ℕ → ι)
    (hE : ∀ j a, j < (QQ).D → (QQ).Bt j ∣ a → a < T → (QQ).E (cstar j a) = a)
    (hthr : ∀ j a, j < (QQ).D → (QQ).Bt j ∣ a → a < T → (QQ).thr0 (cstar j a) = j)
    {ps q : ℝ} (hps0 : 0 < ps) (hps1 : ps ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hEm : Monotone (QQ).E) {xmin : ℝ} (hxmin : 0 < xmin) (hx : ∀ j, xmin ≤ (QQ).xr j) (hBm : (1 : ℝ) ≤ 1 / xmin)
    (hR : 1 ≤ (QQ).R) (hT : 1 / xmin * T ≤ 2 ^ ((QQ).R - 1) * (QQ).θ) (M0 : ℝ) (kk : ℕ) (hM0 : 16 * (QQ).R ≤ M0)
    (hk : 4 * (QQ).R * kk ≤ M0) (hp : q * (Real.exp 1 - 1) ≤ 1 / (32 * (QQ).R)) (s0 : ℕ) (δs : ℝ)
    (hs : ∀ a r : ℕ, a < T → r < (QQ).D →
      ∑ F ∈ (Finset.univ.filter fun c => (QQ).E c = a ∧ (QQ).thr0 c = r).powerset,
        ps ^ F.card * (1 - ps) ^ ((Finset.univ.filter fun c => (QQ).E c = a ∧ (QQ).thr0 c = r).card - F.card) *
          (if s0 < F.card then 1 else 0) ≤ δs)
    (S' : ℕ) (hM0S : M0 ≤ S')
    (hρS : (1 - 1 / (4 * (QQ).R : ℝ)) ^ (QQ).K * ((S' : ℝ) + (s0 + (QQ).D * (QQ).Lv * S')) ≤ S')
    (hsl : ∀ j, ((QQ).D : ℝ) * ((s0 + (QQ).D * (QQ).Lv * S') + ((QQ).Lv - 1 : ℕ) * S') + (QQ).D * s0 + 1 ≤ (QQ).sl j)
    {A B ρ M : ℝ} (hA : 0 ≤ A) (hB0 : 0 ≤ B) (hρ : 0 ≤ ρ) (hM0' : 0 ≤ M) (cz : ℕ → Prop) [DecidablePred cz]
    (hMa : ∀ j, 1 ≤ j → j < (QQ).D → ¬ cz j → ρ * (A + B * √((QQ).Bt j : ℝ)) ≤ M)
    (hMc : Pool.P0250.ccP A B (QQ).Bt (QQ).D ≤ M) :
    ∑ arr, wtv (Pool.P0091.pC (NE := T) (D := (QQ).D) (Lt := Lt) (K := (QQ).K) ps q) arr *
      ∑ yy : Fin T → RC (QQ), Pool.P0202.pw (wR (QQ)) yy *
        Pool.P0250.walkW A B (QQ).Bt (QQ).D ρ (fun j => Pool.P0250.nbad P η L N G γ wE ρG ℓ
          (Pool.P0210.extR (QQ) rc0 yy) (Pool.P0082.ωsC (QQ).E T (QQ).D Lt (QQ).K arr)
          (Pool.P0082.φC T (QQ).D Lt (QQ).K arr) T cstar j) ≤
      Pool.P0259.coarseSum T (QQ).D (QQ).Bt cz (aW A B ρ (QQ).Bt) +
        M * (((QQ).D * (QQ).Lv * (s0 + (QQ).D * (QQ).Lv * S' + 1) : ℝ) /
          (ps * (1 - q) ^ ((QQ).K * ((QQ).D * (2 * Ld + T / 2 ^ Ld + 1)))) +
        (QQ).D * T * (T * (QQ).D * δs + T * (QQ).D * (Lt + 1) * (QQ).K *
          Pool.P0042.delta (Fintype.card ι) q (QQ).R kk M0)) := by
  have hint : ∀ arr (yy : Fin T → RC (QQ)),
      Pool.P0250.walkW A B (QQ).Bt (QQ).D ρ (fun j => Pool.P0250.nbad P η L N G γ wE ρG ℓ
          (Pool.P0210.extR (QQ) rc0 yy) (Pool.P0082.ωsC (QQ).E T (QQ).D Lt (QQ).K arr)
          (Pool.P0082.φC T (QQ).D Lt (QQ).K arr) T cstar j) =
        Pool.P0259.walkRHS T (QQ).D (QQ).Bt (Pool.P0259.nbR (QQ) ℓ Ld T Lt cstar arr yy) (aW A B ρ (QQ).Bt)
          (Pool.P0250.ccP A B (QQ).Bt (QQ).D) := by
    intro arr yy
    simp_rw [nbad_eq_nbR P η L N G γ wE ρG ℓ Ld Lt T hlay hlev rc0 yy arr cstar]
    exact walkW_eq_walkRHS hB.pos T _ _
  simp_rw [hint]
  have key := Pool.P0259.exp_walkRHS_split (QQ) ℓ hL hN hB hLv2 hLt cstar hE hthr hps0 hps1 hq0 hq1 hEm hxmin hx
    hBm hR hT M0 kk hM0 hk hp s0 δs hs S' hM0S hρS hsl (aW A B ρ (QQ).Bt) (Pool.P0250.ccP A B (QQ).Bt (QQ).D) M hM0'
    cz (aW_nonneg hA hB0 hρ _) (fun j hj1 hjD hcz => by
      rw [Bt_mul_aW hB.pos (by omega)]; exact hMa j hj1 hjD hcz) hMc
  have h0 : aW A B ρ (QQ).Bt 0 = 0 := by simp [aW]
  rw [h0, mul_zero, zero_add] at key
  exact key

end Average

end Pool.P0271
