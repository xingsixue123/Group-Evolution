import Pool.P0072.KMachine
import Pool.P0068.Locality
import Pool.P0061.Process
import Pool.P0061.Chain

/-!
# The K-query machine runs P0052's process (P0045 C7, part c)

P0072's machine `kMachine`, driven by a coin path (`runN`: initial sampling bits `s0` and one coin per round), is
compared with P0052's sub-pool process driven by the coins read off that path (`ωsX`: sampling bits, `φX`: filter
bits) and the true cover data `Ctrue` (cumulative epoch losses).

* `Inv`: at the start of round `t` (epoch `a = t / B`) the machine's levels are P0061's start pools `SP … a`,
  `D c g` is the loss of `c`'s arm since the later entry of `c, g`, `cnt c` is the in-epoch loss, and pool copies
  entered by epoch `a`.
* `agree_Cdat`: at an epoch end, the machine's rebuilt cover data agree with `Ctrue` on the pool's breakpoints
  (P0068 `AgreeOn`).
* `inv_addBits` (one round), `inv_endEpoch` (merges and sampling, via P0068 `mergeUpTo_congr_bp`), `inv_init`.
* **`inv_run`**: if no cap binds up to epoch `t / B` (`NoCap`: start pool levels have `≤ M` copies, levels above
  `Lv` are empty) and `t ≤ NE·B`, the invariant holds at round `t`.
* `hedgeAt_eq`, **`sum_hedgeAt_epoch`**: then the machine's expected losses over epoch `a` sum to P0061's
  `hedgeLoss` of Hedge over the start pool of epoch `a` (when it is nonempty).
-/

open Finset

namespace Pool.P0080

open Pool.P0001 Pool.P0015 Pool.P0030 Pool.P0042 Pool.P0072
open scoped Pool.P0072

variable {n NE B Lv M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ) (lev : ℕ → ℕ)

/-- The run on an infinite coin path. -/
noncomputable def runN (ℓ : LossSeq n) (s0 : Fin n → Bool) (ω : ℕ → Coin n NE Lv K') (t : ℕ) :
    St n NE B Lv M :=
  runK θ R K' lev ℓ s0 t (fun i => ω i.val)

theorem runN_succ (ℓ : LossSeq n) (s0 : Fin n → Bool) (ω : ℕ → Coin n NE Lv K') (t : ℕ) :
    runN (B := B) (M := M) θ R K' lev ℓ s0 ω (t + 1) =
      stepR θ R K' lev ℓ t (runN θ R K' lev ℓ s0 ω t) (ω t) := by
  simp only [runN, runK]
  rfl

/-- The loss bit of copy `c`'s arm at round `u`. -/
def bitR (ℓ : LossSeq n) (u : ℕ) (c : Cp n NE) : ℕ := (ℓ u (armOf c)).toNat

variable (B) in
/-- True cumulative epoch losses of the copies (P0052's cover data `C` in the K-query setting). -/
noncomputable def Ctrue (ℓ : LossSeq n) (c : Cp n NE) (e : ℕ) : ℝ := ∑ u ∈ range (e * B), (bitR ℓ u c : ℝ)

variable (B) in
/-- P0052's sampling coins read off the coin path: copy `c` is sampled iff its arm's bit in the sampling coins
of its entry epoch is true (initial coins for epoch `0`, the coin of round `e·B − 1` for epoch `e ≥ 1`). -/
def ωsX (s0 : Fin n → Bool) (ω : ℕ → Coin n NE Lv K') (c : Cp n NE) : Bool :=
  if Ep c = 0 then s0 (armOf c) else (ω (Ep c * B - 1)).1 (armOf c)

variable (B) in
/-- P0052's filter coins read off the coin path: the merges at the end of epoch `a` use the coin of round
`a·B + B − 1`. -/
def φX (ω : ℕ → Coin n NE Lv K') : ℕ → ℕ → Fin K' → Cp n NE → Bool := fun a => φM (ω (a * B + (B - 1))).2 a

/-- Sub-pools as a `Fin (Lv+1)`-indexed family. -/
def finL (P : ℕ → Finset (Cp n NE)) : Fin (Lv + 1) → Finset (Cp n NE) := fun ℓ => P ℓ

theorem toN_finL {P : ℕ → Finset (Cp n NE)} (h : ∀ ℓ, Lv < ℓ → P ℓ = ∅) : toN (finL (Lv := Lv) P) = P := by
  funext ℓ
  unfold toN finL
  split_ifs with hℓ
  · rfl
  · exact (h ℓ (by omega)).symm

theorem mem_pool_iff {L : Fin (Lv + 1) → Finset (Cp n NE)} {c : Cp n NE} : c ∈ pool L ↔ ∃ ℓ, c ∈ L ℓ := by
  simp [pool]

/-- The observed bit of a pool copy is its arm's loss bit. -/
theorem bitOf_qobs {U : Finset (Cp n NE)} {c : Cp n NE} (hc : c ∈ U) (hU : U.card ≤ Sq Lv M) (i : Fin n)
    (v : Fin n → Bool) :
    bitOf (Sq Lv M) U (qobs (i, qlist (Sq Lv M) U) v) c = (v (armOf c)).toNat := by
  have hmem : c ∈ plist U := mem_plist.mpr hc
  have hidx : (plist U).idxOf c < (plist U).length := List.idxOf_lt_length_of_mem hmem
  have hS : (plist U).idxOf c < Sq Lv M := by rw [length_plist] at hidx; omega
  simp only [bitOf, dif_pos hS, qobs, qlist, dif_pos hidx, List.getElem_idxOf]

theorem sadd_val {m : ℕ} (x : Fin (m + 1)) (b : ℕ) (h : x.val + b ≤ m) : (sadd x b).val = x.val + b := by
  simp only [sadd, Nat.min_eq_left h]

theorem bitR_le (ℓ : LossSeq n) (u : ℕ) (c : Cp n NE) : bitR ℓ u c ≤ 1 := by
  unfold bitR; cases ℓ u (armOf c) <;> simp

theorem sum_bitR_le (ℓ : LossSeq n) (c : Cp n NE) (p q : ℕ) : ∑ u ∈ Ico p q, bitR ℓ u c ≤ q - p := by
  calc ∑ u ∈ Ico p q, bitR ℓ u c ≤ ∑ _u ∈ Ico p q, 1 := Finset.sum_le_sum fun u _ => bitR_le ℓ u c
    _ = q - p := by simp

/-- Interval sums of the loss bits are differences of `Ctrue`. -/
theorem Ctrue_sub (ℓ : LossSeq n) (c : Cp n NE) {x y : ℕ} (h : x ≤ y) :
    Ctrue B ℓ c y - Ctrue B ℓ c x = ∑ u ∈ Ico (x * B) (y * B), (bitR ℓ u c : ℝ) := by
  unfold Ctrue
  rw [Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_right B h)]

variable {θ R K' lev}

/-- Merge inputs within an epoch consist of copies of the start-of-epoch pools. -/
theorem stage_inP (C : Cp n NE → ℕ → ℝ) (φ : ℕ → ℕ → Fin K' → Cp n NE → Bool) (a : ℕ)
    (P : ℕ → Finset (Cp n NE)) (m j : ℕ) {f : Cp n NE}
    (hf : f ∈ Pool.P0052.stage Ep C θ R K' φ a P m j) : Pool.P0061.InP P f := by
  cases m with
  | zero => exact ⟨j, hf⟩
  | succ m => exact Pool.P0061.inP_mergeUpTo Ep C θ R K' m ⟨j, hf⟩

variable (θ R K' lev)

/-- The invariant at the start of round `t` (epoch `a = t / B`): the machine's levels are P0061's start pools of
epoch `a`, `D c g` is the loss of `c`'s arm since the later of the two entry epochs, `cnt` is the in-epoch loss, and
pool copies entered by epoch `a`. -/
structure Inv (ℓ : LossSeq n) (P : ℕ → Finset (Cp n NE)) (a t : ℕ) (x : Raw n NE B Lv) : Prop where
  lv : x.1 = finL P
  D : ∀ c g, c ∈ pool x.1 → g ∈ pool x.1 → (x.2.1 c g).val = ∑ u ∈ Ico (max (Ep c) (Ep g) * B) t, bitR ℓ u c
  cnt : ∀ c, c ∈ pool x.1 → (x.2.2 c).val = ∑ u ∈ Ico (a * B) t, bitR ℓ u c
  ep : ∀ c, c ∈ pool x.1 → Ep c ≤ a

/-- At the end of epoch `a` (data counted up to round `(a+1)B`), the rebuilt cover data agree with the true
cumulative losses on the pool's breakpoints. -/
theorem agree_Cdat (ℓ : LossSeq n) (P : ℕ → Finset (Cp n NE)) (a : ℕ) (x : Raw n NE B Lv)
    (hD : ∀ c g, c ∈ pool x.1 → g ∈ pool x.1 →
      (x.2.1 c g).val = ∑ u ∈ Ico (max (Ep c) (Ep g) * B) ((a + 1) * B), bitR ℓ u c)
    (hep : ∀ c, c ∈ pool x.1 → Ep c ≤ a) :
    Pool.P0068.AgreeOn Ep (Ctrue B ℓ) (Cdat x) (pool x.1) (Pool.P0068.bp Ep (a + 1) (pool x.1)) := by
  classical
  have key : ∀ c ∈ pool x.1, ∀ e ∈ Pool.P0068.bp Ep (a + 1) (pool x.1), Ep c ≤ e →
      Cdat x c e = Ctrue B ℓ c e - Ctrue B ℓ c (Ep c) := by
    intro c hc e he hce
    have hcc : ((x.2.1 c c).val : ℝ) = Ctrue B ℓ c (a + 1) - Ctrue B ℓ c (Ep c) := by
      rw [hD c c hc hc, max_self, Ctrue_sub ℓ c (by have := hep c hc; omega)]
      push_cast; rfl
    unfold Cdat
    rcases he with he | ⟨g0, hg0, rfl⟩
    · subst he
      have hno : ¬ ∃ g, g ∈ pool x.1 ∧ Ep g = a + 1 ∧ Ep c ≤ a + 1 := by
        rintro ⟨g, hg, hge, -⟩; have := hep g hg; omega
      rw [dif_neg hno, sub_zero, hcc]
    · have hex : ∃ g, g ∈ pool x.1 ∧ Ep g = Ep g0 ∧ Ep c ≤ Ep g0 := ⟨g0, hg0, rfl, hce⟩
      rw [dif_pos hex, hcc]
      obtain ⟨hgm, hge, -⟩ := Classical.choose_spec hex
      rw [hD c _ hc hgm, hge, max_eq_right hce]
      push_cast
      rw [← Ctrue_sub ℓ c (by have := hep g0 hg0; omega)]
      ring
  intro f hf e₁ he₁ e₂ he₂ hle₁ hle₂
  unfold Lint
  rw [key f hf e₁ he₁ hle₁, key f hf e₂ he₂ (le_trans hle₁ hle₂)]
  ring

/-- One round of observations keeps the invariant (within the epoch; at the last round the data reach `(a+1)B`). -/
theorem inv_addBits (ℓ : LossSeq n) (P : ℕ → Finset (Cp n NE)) (a t : ℕ) (x : St n NE B Lv M)
    (hinv : Inv ℓ P a t x.1) (hat : a * B ≤ t) (hta : t < a * B + B) (hT : t + 1 ≤ NE * B) :
    Inv ℓ P a (t + 1) (addBits (Sq Lv M) x.1 (qobs (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
      qlist (Sq Lv M) (pool x.1.1)) (ℓ t))) := by
  have hcard : (pool x.1.1).card ≤ Sq Lv M := card_pool_le x.2.1
  refine ⟨hinv.lv, fun c g hc hg => ?_, fun c hc => ?_, hinv.ep⟩
  · simp only [addBits] at hc hg ⊢
    rw [if_pos ⟨hc, hg⟩, sadd_val _ _ ?_, hinv.D c g hc hg, bitOf_qobs hc hcard]
    · have hle : max (Ep c) (Ep g) * B ≤ t := by
        have := hinv.ep c hc; have := hinv.ep g hg
        calc max (Ep c) (Ep g) * B ≤ a * B := Nat.mul_le_mul_right B (max_le (by assumption) (by assumption))
          _ ≤ t := hat
      rw [Finset.sum_Ico_succ_top hle]; rfl
    · rw [hinv.D c g hc hg, bitOf_qobs hc hcard]
      have h1 := sum_bitR_le ℓ c (max (Ep c) (Ep g) * B) t
      have h2 : (ℓ t (armOf c)).toNat ≤ 1 := bitR_le ℓ t c
      omega
  · simp only [addBits] at hc ⊢
    rw [if_pos hc, sadd_val _ _ ?_, hinv.cnt c hc, bitOf_qobs hc hcard]
    · rw [Finset.sum_Ico_succ_top hat]; rfl
    · rw [hinv.cnt c hc, bitOf_qobs hc hcard]
      have h1 := sum_bitR_le ℓ c (a * B) t
      have h2 : (ℓ t (armOf c)).toNat ≤ 1 := bitR_le ℓ t c
      omega

/-- `mergeUpTo` reads the filter coins only at its own epoch. -/
theorem mergeUpTo_congr_φ (C : Cp n NE → ℕ → ℝ) {φ φ' : ℕ → ℕ → Fin K' → Cp n NE → Bool} (a : ℕ)
    (h : φ a = φ' a) : ∀ m P, Pool.P0052.mergeUpTo Ep C θ R K' φ a m P = Pool.P0052.mergeUpTo Ep C θ R K' φ' a m P
  | 0, P => by simp only [Pool.P0052.mergeUpTo, Pool.P0052.mergeOne, h]
  | m + 1, P => by
    simp only [Pool.P0052.mergeUpTo]
    rw [mergeUpTo_congr_φ C a h m P]
    simp only [Pool.P0052.mergeOne, h]

variable (B) in
/-- P0061's start pools of the P0052 process driven by the coin path. -/
noncomputable abbrev SP (ℓ : LossSeq n) (s0 : Fin n → Bool) (ω : ℕ → Coin n NE Lv K') (a : ℕ) :
    ℕ → Finset (Cp n NE) :=
  Pool.P0061.startPool Ep (Ctrue B ℓ) θ R K' lev (ωsX B K' s0 ω) (φX B K' ω) a

theorem capM_eq {X : Finset (Cp n NE)} (h : X.card ≤ M) : capM (M := M) X = X := by
  unfold capM; rw [if_pos h]

theorem newAtM_eq (s0 : Fin n → Bool) (ω : ℕ → Coin n NE Lv K') (a t : ℕ) (ht : (a + 1) * B - 1 = t) :
    newAtM (ω t).1 (a + 1) = Pool.P0052.newAt Ep (ωsX B K' s0 ω) (a + 1) := by
  ext c
  unfold newAtM Pool.P0052.newAt
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ωsX]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [if_neg (by omega), h1, ht]; exact h2
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [if_neg (by omega), h1, ht] at h2; exact h2

theorem mem_pool_finL {P : ℕ → Finset (Cp n NE)} (h : ∀ j, Lv < j → P j = ∅) {c : Cp n NE} :
    c ∈ pool (finL (Lv := Lv) P) ↔ Pool.P0061.InP P c := by
  rw [mem_pool_iff]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    by_cases hjL : j < Lv + 1
    · exact ⟨⟨j, hjL⟩, hj⟩
    · rw [h j (by omega)] at hj; simp at hj

open Classical in
theorem endEpoch_D (x : Raw n NE B Lv) (s : Fin n → Bool) (filt : Fin (Lv + 1) × Fin K' × Cp n NE → Bool)
    (a : ℕ) (c g : Cp n NE) :
    (endEpoch (M := M) θ R K' lev x s filt a).2.1 c g =
      if c ∈ pool (endEpoch (M := M) θ R K' lev x s filt a).1 ∧ g ∈ pool (endEpoch (M := M) θ R K' lev x s filt a).1 ∧
        c ∉ newAtM s (a + 1) ∧ g ∉ newAtM s (a + 1) then x.2.1 c g else 0 := by
  simp only [endEpoch]
  congr

theorem endEpoch_cnt (x : Raw n NE B Lv) (s : Fin n → Bool) (filt : Fin (Lv + 1) × Fin K' × Cp n NE → Bool)
    (a : ℕ) (c : Cp n NE) : (endEpoch (M := M) θ R K' lev x s filt a).2.2 c = 0 := by
  simp only [endEpoch]

/-- **The epoch-end step keeps the invariant**: if no cap binds, the machine's merges and sampling at the end of
epoch `a` reproduce P0052's process. -/
theorem inv_endEpoch (ℓ : LossSeq n) (s0 : Fin n → Bool) (ω : ℕ → Coin n NE Lv K') (a t : ℕ)
    (x : St n NE B Lv M) (hB : 0 < B) (ht : t = a * B + (B - 1)) (hT : t + 1 ≤ NE * B)
    (hinv : Inv ℓ (SP B θ R K' lev ℓ s0 ω a) a t x.1)
    (hhi : ∀ j, Lv < j → SP B θ R K' lev ℓ s0 ω a j = ∅)
    (hhi' : ∀ j, Lv < j → SP B θ R K' lev ℓ s0 ω (a + 1) j = ∅)
    (hcap : ∀ j, (SP B θ R K' lev ℓ s0 ω (a + 1) j).card ≤ M) :
    Inv ℓ (SP B θ R K' lev ℓ s0 ω (a + 1)) (a + 1) (t + 1)
      (endEpoch (M := M) θ R K' lev (addBits (Sq Lv M) x.1 (qobs (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
        qlist (Sq Lv M) (pool x.1.1)) (ℓ t))) (ω t).1 (ω t).2 a) := by
  classical
  set x' := addBits (Sq Lv M) x.1 (qobs (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
        qlist (Sq Lv M) (pool x.1.1)) (ℓ t)) with hx'def
  have hat : a * B ≤ t := by omega
  have hta : t < a * B + B := by omega
  have hx' : Inv ℓ (SP B θ R K' lev ℓ s0 ω a) a (t + 1) x' := inv_addBits ℓ _ a t x hinv hat hta hT
  have ht1 : t + 1 = (a + 1) * B := by rw [ht]; rw [Nat.add_mul, one_mul]; omega
  -- the pool of `x'` is the start pool of epoch `a`
  have hpool : ∀ c, c ∈ pool x'.1 ↔ Pool.P0061.InP (SP B θ R K' lev ℓ s0 ω a) c := by
    intro c; rw [hx'.lv]; exact mem_pool_finL hhi
  -- merges: rebuilt cover data and the machine's filter coins give P0052's merges
  have hφ : φM (ω t).2 a = φX B K' ω a := by simp only [φX, ht]
  have hmerge : Pool.P0052.mergeUpTo Ep (Cdat x') θ R K' (φM (ω t).2) a (lev a) (toN x'.1) =
      Pool.P0052.pools Ep (Ctrue B ℓ) θ R K' lev (ωsX B K' s0 ω) (φX B K' ω) (a + 1) := by
    rw [hx'.lv, toN_finL hhi, mergeUpTo_congr_φ θ R K' (Cdat x') a hφ]
    have hD' : ∀ c g, c ∈ pool x'.1 → g ∈ pool x'.1 →
        (x'.2.1 c g).val = ∑ u ∈ Ico (max (Ep c) (Ep g) * B) ((a + 1) * B), bitR ℓ u c := by
      intro c g hc hg; rw [← ht1]; exact hx'.D c g hc hg
    have hag := agree_Cdat ℓ (SP B θ R K' lev ℓ s0 ω a) a x' hD' hx'.ep
    refine (Pool.P0068.mergeUpTo_congr_bp θ R K' (φX B K' ω) a _ (lev a) fun m' _ => ?_).symm
    have hsub : Pool.P0052.stage Ep (Ctrue B ℓ) θ R K' (φX B K' ω) a (SP B θ R K' lev ℓ s0 ω a) m' (m' + 1) ∪
        Pool.P0052.stage Ep (Ctrue B ℓ) θ R K' (φX B K' ω) a (SP B θ R K' lev ℓ s0 ω a) m' m' ⊆ pool x'.1 := by
      intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact (hpool f).mpr (stage_inP _ _ a _ m' _ hf)
      · exact (hpool f).mpr (stage_inP _ _ a _ m' _ hf)
    exact (hag.mono hsub).mono_set (Pool.P0068.bp_mono hsub)
  -- P0052's next start pool: level 0 = new copies, other levels = merge output
  set Pn := Pool.P0052.pools Ep (Ctrue B ℓ) θ R K' lev (ωsX B K' s0 ω) (φX B K' ω) (a + 1) with hPn
  set nw := Pool.P0052.newAt Ep (ωsX B K' s0 ω) (a + 1) with hnw
  have hp0 : Pn 0 = ∅ := Pool.P0052.pools_zero_level Ep (Ctrue B ℓ) θ R K' lev _ _ _
  have hSP0 : SP B θ R K' lev ℓ s0 ω (a + 1) 0 = nw := by
    show Function.update Pn 0 (Pn 0 ∪ nw) 0 = nw
    rw [Function.update_self, hp0, Finset.empty_union]
  have hSPj : ∀ j, j ≠ 0 → SP B θ R K' lev ℓ s0 ω (a + 1) j = Pn j := by
    intro j hj
    show Function.update Pn 0 (Pn 0 ∪ nw) j = Pn j
    rw [Function.update_of_ne hj]
  have hPncard : ∀ j, (Pn j).card ≤ M := by
    intro j
    by_cases hj : j = 0
    · subst hj; rw [hp0]; simp
    · rw [← hSPj j hj]; exact hcap j
  have hnew : newAtM (ω t).1 (a + 1) = nw := newAtM_eq K' s0 ω a t (by omega)
  have hL1 : mergedLv (M := M) θ R K' lev x' (ω t).2 a = fun j : Fin (Lv + 1) => Pn j := by
    funext j
    simp only [mergedLv]
    rw [hmerge, capM_eq (hPncard j)]
  have hlv : (endEpoch (M := M) θ R K' lev x' (ω t).1 (ω t).2 a).1 = finL (SP B θ R K' lev ℓ s0 ω (a + 1)) := by
    simp only [endEpoch]
    rw [hL1, hnew]
    funext j
    by_cases hj : j = 0
    · subst hj
      rw [Function.update_self]
      simp only [finL, Fin.val_zero]
      rw [hp0, Finset.empty_union, capM_eq (by rw [← hSP0]; exact hcap 0), hSP0]
    · rw [Function.update_of_ne hj]
      simp only [finL]
      rw [hSPj j (fun h => hj (Fin.ext h))]
  -- membership in the new pool
  have hmem : ∀ c, c ∈ pool (endEpoch (M := M) θ R K' lev x' (ω t).1 (ω t).2 a).1 →
      (c ∈ nw ∧ Ep c = a + 1) ∨ (c ∉ nw ∧ c ∈ pool x'.1) := by
    intro c hc
    rw [hlv, mem_pool_finL hhi'] at hc
    obtain ⟨j, hj⟩ := hc
    by_cases hj0 : j = 0
    · subst hj0
      rw [hSP0] at hj
      left
      refine ⟨hj, ?_⟩
      rw [hnw] at hj
      unfold Pool.P0052.newAt at hj
      exact (Finset.mem_filter.mp hj).2.1
    · rw [hSPj j hj0] at hj
      have hin : Pool.P0061.InP (SP B θ R K' lev ℓ s0 ω a) c :=
        Pool.P0061.inP_mergeUpTo Ep (Ctrue B ℓ) θ R K' (lev a) ⟨j, hj⟩
      have hcx : c ∈ pool x'.1 := (hpool c).mpr hin
      right
      refine ⟨fun hcn => ?_, hcx⟩
      rw [hnw] at hcn
      unfold Pool.P0052.newAt at hcn
      have := (Finset.mem_filter.mp hcn).2.1
      have := hx'.ep c hcx
      omega
  refine ⟨hlv, fun c g hc hg => ?_, fun c _ => ?_, fun c hc => ?_⟩
  · rw [endEpoch_D, hnew]
    rcases hmem c hc with ⟨hcn, hce⟩ | ⟨hcn, hcx⟩
    · rw [if_neg (fun h => h.2.2.1 hcn), Finset.Ico_eq_empty_of_le
        (by rw [ht1]; exact Nat.mul_le_mul_right B (le_max_of_le_left hce.ge)), Finset.sum_empty]
      rfl
    · rcases hmem g hg with ⟨hgn, hge⟩ | ⟨hgn, hgx⟩
      · rw [if_neg (fun h => h.2.2.2 hgn), Finset.Ico_eq_empty_of_le
          (by rw [ht1]; exact Nat.mul_le_mul_right B (le_max_of_le_right hge.ge)), Finset.sum_empty]
        rfl
      · rw [if_pos ⟨hc, hg, hcn, hgn⟩]
        exact hx'.D c g hcx hgx
  · rw [endEpoch_cnt, show t + 1 = (a + 1) * B from ht1, Finset.Ico_self, Finset.sum_empty]
    rfl
  · rcases hmem c hc with ⟨_, hce⟩ | ⟨_, hcx⟩
    · omega
    · have := hx'.ep c hcx; omega

theorem div_mod_succ {B t : ℕ} (hB : 0 < B) :
    ((t + 1) % B = 0 ∧ (t + 1) / B = t / B + 1 ∧ t = t / B * B + (B - 1)) ∨
      ((t + 1) % B ≠ 0 ∧ (t + 1) / B = t / B) := by
  have h1 := Nat.div_add_mod t B
  have h2 := Nat.mod_lt t hB
  rcases Nat.lt_or_ge (t % B + 1) B with h | h
  · right
    have e := (Nat.div_mod_unique hB).mpr (show t % B + 1 + B * (t / B) = t + 1 ∧ t % B + 1 < B by
      constructor <;> [linarith; exact h])
    refine ⟨by rw [e.2]; omega, e.1⟩
  · left
    have hr : t % B + 1 = B := by omega
    have e := (Nat.div_mod_unique hB).mpr (show 0 + B * (t / B + 1) = t + 1 ∧ 0 < B by
      constructor <;> [nlinarith; exact hB])
    refine ⟨e.2, e.1, ?_⟩
    have : t = B * (t / B) + t % B := h1.symm
    rw [Nat.mul_comm] at this
    omega

variable (B M) in
/-- No cap binds up to epoch `a`: every start pool level has at most `M` copies, and levels above `Lv` are empty. -/
def NoCap (ℓ : LossSeq n) (s0 : Fin n → Bool) (ω : ℕ → Coin n NE Lv K') (a : ℕ) : Prop :=
  ∀ a' ≤ a, (∀ j, (SP B θ R K' lev ℓ s0 ω a' j).card ≤ M) ∧ (∀ j, Lv < j → SP B θ R K' lev ℓ s0 ω a' j = ∅)

theorem inv_init (ℓ : LossSeq n) (s0 : Fin n → Bool) (ω : ℕ → Coin n NE Lv K')
    (h0 : (∀ j, (SP B θ R K' lev ℓ s0 ω 0 j).card ≤ M)) :
    Inv ℓ (SP B θ R K' lev ℓ s0 ω 0) 0 0 (initRaw (M := M) (B := B) (Lv := Lv) s0) := by
  classical
  have hnew : newAtM s0 0 = Pool.P0052.newAt Ep (ωsX B K' s0 ω) 0 := by
    ext c
    unfold newAtM Pool.P0052.newAt
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ωsX]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [if_pos h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [if_pos h1] at h2; exact h2⟩
  have hSP0 : ∀ j, SP B θ R K' lev ℓ s0 ω 0 j =
      if j = 0 then Pool.P0052.newAt Ep (ωsX B K' s0 ω) 0 else ∅ := by
    intro j
    have hp : Pool.P0052.pools Ep (Ctrue B ℓ) θ R K' lev (ωsX B K' s0 ω) (φX B K' ω) 0 = fun _ => ∅ := rfl
    show Function.update (Pool.P0052.pools Ep (Ctrue B ℓ) θ R K' lev (ωsX B K' s0 ω) (φX B K' ω) 0) 0
      (Pool.P0052.pools Ep (Ctrue B ℓ) θ R K' lev (ωsX B K' s0 ω) (φX B K' ω) 0 0 ∪
        Pool.P0052.newAt Ep (ωsX B K' s0 ω) 0) j = _
    rw [hp]
    by_cases hj : j = 0
    · subst hj; rw [Function.update_self, if_pos rfl]; simp
    · rw [Function.update_of_ne hj, if_neg hj]
  have hlv : (initRaw (M := M) (B := B) (Lv := Lv) s0).1 = finL (SP B θ R K' lev ℓ s0 ω 0) := by
    funext j
    simp only [initRaw, finL]
    by_cases hj : j = 0
    · subst hj
      rw [Function.update_self, Fin.val_zero, hSP0, if_pos rfl, hnew]
      exact capM_eq (by have := h0 0; rw [hSP0, if_pos rfl] at this; exact this)
    · rw [Function.update_of_ne hj, hSP0, if_neg (show (j : ℕ) ≠ 0 from fun h => hj (Fin.ext h))]
  refine ⟨hlv, fun c g _ _ => by simp [initRaw], fun c _ => by simp [initRaw], fun c hc => ?_⟩
  simp only [initRaw] at hc
  rw [mem_pool_iff] at hc
  obtain ⟨j, hj⟩ := hc
  by_cases hj0 : j = 0
  · subst hj0
    rw [Function.update_self] at hj
    unfold capM at hj
    split_ifs at hj
    · unfold newAtM at hj; have := (Finset.mem_filter.mp hj).2.1; omega
    · simp at hj
  · rw [Function.update_of_ne hj0] at hj; simp at hj

/-- **Correspondence**: as long as no cap binds, the machine's state at the start of every round `t ≤ NE·B` has
P0061's start pools of epoch `t / B` as levels, the true losses since entry as data, and the in-epoch losses as
counts. -/
theorem inv_run (ℓ : LossSeq n) (s0 : Fin n → Bool) (ω : ℕ → Coin n NE Lv K') (hB : 0 < B) :
    ∀ t, t ≤ NE * B → NoCap B M θ R K' lev ℓ s0 ω (t / B) →
      Inv ℓ (SP B θ R K' lev ℓ s0 ω (t / B)) (t / B) t (runN (B := B) (M := M) θ R K' lev ℓ s0 ω t).1 := by
  intro t
  induction t with
  | zero =>
    intro _ hnc
    simp only [Nat.zero_div]
    exact inv_init θ R K' lev ℓ s0 ω (hnc 0 (by simp)).1
  | succ t ih =>
    intro hT hnc
    rw [runN_succ]
    rcases div_mod_succ (t := t) hB with ⟨hm, hd, ht⟩ | ⟨hm, hd⟩
    · rw [hd] at hnc ⊢
      have hih := ih (by omega) (fun a' ha' => hnc a' (by omega))
      have hstep : (stepR θ R K' lev ℓ t (runN (B := B) (M := M) θ R K' lev ℓ s0 ω t) (ω t)).1 =
          endEpoch (M := M) θ R K' lev (addBits (Sq Lv M) (runN (B := B) (M := M) θ R K' lev ℓ s0 ω t).1
            (qobs (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, qlist (Sq Lv M) (pool (runN (B := B) (M := M) θ R K' lev ℓ s0 ω t).1.1))
              (ℓ t))) (ω t).1 (ω t).2 (t / B) := by
        simp only [stepR, if_pos hm]
      rw [hstep]
      exact inv_endEpoch θ R K' lev ℓ s0 ω (t / B) t _ hB ht hT hih (hnc (t / B) (by omega)).2
        (hnc (t / B + 1) le_rfl).2 (hnc (t / B + 1) le_rfl).1
    · rw [hd] at hnc ⊢
      have hih := ih (by omega) hnc
      have hstep : (stepR θ R K' lev ℓ t (runN (B := B) (M := M) θ R K' lev ℓ s0 ω t) (ω t)).1 =
          addBits (Sq Lv M) (runN (B := B) (M := M) θ R K' lev ℓ s0 ω t).1
            (qobs (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, qlist (Sq Lv M) (pool (runN (B := B) (M := M) θ R K' lev ℓ s0 ω t).1.1))
              (ℓ t)) := by
        simp only [stepR, if_neg hm]
      rw [hstep]
      exact inv_addBits ℓ _ (t / B) t _ hih (Nat.div_mul_le_self t B)
        (by have := Nat.lt_div_mul_add (a := t) hB; linarith) hT

variable (B) in
/-- The losses of epoch `a`, as seen by Hedge within the epoch. -/
noncomputable def xE (ℓ : LossSeq n) (a : ℕ) : ℕ → Cp n NE → ℝ := fun r c => (bitR ℓ (a * B + r) c : ℝ)

/-- **Hedge correspondence (one round).** If the invariant holds at round `a·B + r` and the pool is nonempty, the
machine's expected loss at that round is P0061's per-round Hedge term over the pool. -/
theorem hedgeAt_eq (η : ℝ) (ℓ : LossSeq n) (P : ℕ → Finset (Cp n NE)) (a r : ℕ) (x : St n NE B Lv M)
    (hinv : Inv ℓ P a (a * B + r) x.1) (hne : (pool x.1.1).Nonempty) :
    hedgeAt η ℓ (a * B + r) x = ∑ j : pool x.1.1, Pool.P0009.prob (fun _ => (1 : ℝ)) η
      (fun r (j : pool x.1.1) => xE B ℓ a r j.1) r j * xE B ℓ a r j.1 := by
  classical
  unfold hedgeAt actM
  rw [dif_pos hne, E_map]
  unfold E
  -- the Hedge distribution in closed form
  have hpmf : ∀ c, ((hedgePMF η x.1 hne) c).toReal = hw η x.1 c / ∑ c', hw η x.1 c' := by
    intro c
    simp only [hedgePMF, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (div_nonneg (hw_nonneg η x.1 c) (Finset.sum_nonneg fun c' _ => hw_nonneg η x.1 c'))
  -- counts are the cumulative losses within the epoch
  have hcum : ∀ j : pool x.1.1, ((x.1.2.2 j.1).val : ℝ) =
      Pool.P0009.cum (fun r (j : pool x.1.1) => xE B ℓ a r j.1) r j := by
    intro j
    rw [hinv.cnt j.1 j.2]
    unfold Pool.P0009.cum xE
    push_cast
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  have hZ : ∑ c', hw η x.1 c' = ∑ j : pool x.1.1, Pool.P0009.weight (fun _ => (1 : ℝ)) η
      (fun r (j : pool x.1.1) => xE B ℓ a r j.1) r j := by
    rw [← Finset.sum_subset (Finset.subset_univ (pool x.1.1)) (fun c _ hc => by unfold hw; rw [if_neg hc]),
      ← Finset.sum_coe_sort (pool x.1.1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold hw Pool.P0009.weight
    rw [if_pos j.2, hcum j, one_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (pool x.1.1)) (fun c _ hc => by
      rw [hpmf c]; unfold hw; rw [if_neg hc]; simp), ← Finset.sum_coe_sort (pool x.1.1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpmf, hZ]
  unfold Pool.P0009.prob Pool.P0009.weight
  unfold hw
  rw [if_pos j.2, hcum j, one_mul]
  unfold xE bitR
  simp

/-- **Hedge correspondence (one epoch).** If no cap binds up to epoch `a`, `(a+1)B ≤ NE·B` and the start pool of
epoch `a` is nonempty, the machine's expected losses over epoch `a` sum to P0061's `hedgeLoss` of Hedge over that
pool on the epoch's losses. -/
theorem sum_hedgeAt_epoch (η : ℝ) (ℓ : LossSeq n) (s0 : Fin n → Bool) (ω : ℕ → Coin n NE Lv K') (hB : 0 < B)
    (a : ℕ) (hT : (a + 1) * B ≤ NE * B) (hnc : NoCap B M θ R K' lev ℓ s0 ω a)
    (hne : (pool (finL (Lv := Lv) (SP B θ R K' lev ℓ s0 ω a))).Nonempty) :
    ∑ r ∈ range B, hedgeAt η ℓ (a * B + r) (runN (B := B) (M := M) θ R K' lev ℓ s0 ω (a * B + r)) =
      Pool.P0061.hedgeLoss (pool (finL (Lv := Lv) (SP B θ R K' lev ℓ s0 ω a))) η B (xE B ℓ a) := by
  unfold Pool.P0061.hedgeLoss
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrB : r < B := Finset.mem_range.mp hr
  have hdiv : (a * B + r) / B = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hrB, zero_add]
  have hinv := inv_run (M := M) θ R K' lev ℓ s0 ω hB (a * B + r) (by nlinarith) (by rw [hdiv]; exact hnc)
  rw [hdiv] at hinv
  have hU : pool (runN (B := B) (M := M) θ R K' lev ℓ s0 ω (a * B + r)).1.1 =
      pool (finL (Lv := Lv) (SP B θ R K' lev ℓ s0 ω a)) := by rw [hinv.lv]
  rw [hedgeAt_eq η ℓ _ a r _ hinv (by rw [hU]; exact hne)]
  rw [hU]

end Pool.P0080
