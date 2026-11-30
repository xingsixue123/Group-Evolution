import Pool.P0084.Machine
import Pool.P0071.Regret
import Pool.P0079.Recipe

/-!
# Expected regret of P0078's K-query pool machine (P0084's loss bound + P0071's assembly + P0079's parameters)

* `regret_le`: for the machine with levels `0..L+1`, Peng–Rubinstein's schedule `levPR L`, `(L+2)·S` queries,
  and any `θ ≥ 0`, `η > 0`, `0 < ps ≤ 1`, `0 ≤ q < 1`, `s0 ≤ S`: its regret over `NE·B + 1` days is at most
  `1 + (θ + log(NE·n)/η + ηB/2)·NE + B·(L+2)(S+1)/(ps(1−q)^{K(2L+NE/2^L+1)}) + 3·NE·B·P(Bad)`. Here `Bad` is the
  event "some sub-pool exceeds `S` or some epoch samples more than `s0` copies" on P0063's coin array with levels
  `0..L`.
  * The machine's coin array has one more (unused) filter level. It is dropped by `sum_bw2_resA`, a marginal over
    the coordinates read through `resA` / `extA`.
  * P0071's `expected_bound` is applied with the learner `A ω u = cost` (Hedge over the start pool, or `B`). Its
    hypothesis `hA` holds on every run, via `cost_le_member` with `Rh = log(NE·n)/η + ηB/2` and `|pool| ≤ NE·n`.
* `pbad_le`: with P0079's parameters, `P(Bad) ≤ NE·e^{e−2−s0p} + NE·(Lp+1)·Kp·2·(NE·n+1)^{−3}`. It uses P0063's
  `prob_not_goodRun`, P0052's `pools_card_le` and P0079's `delta_le`.
* **`regret_concrete`**: with P0079's parameters, the regret over `NE·B + 1` days is at most
  `1 + (1 + log(NE·n)/η + ηB/2)·NE + 2n·B·(Lp+2)(Sp+1) + 3·NE·B·(NE·e^{e−2−s0p} + NE·(Lp+1)·Kp·2·(NE·n+1)^{−3})`.
-/

open Finset Pool.P0001 Pool.P0015 Pool.P0052 Pool.P0078 Pool.P0046

namespace Pool.P0087

variable {n NE B L K R : ℕ} [NeZero n]

section Levels

variable (θ : ℝ) (ℓs : LossSeq n)

theorem SP_empty_high (ω : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool) (a ℓ : ℕ) (hℓ : L + 2 ≤ ℓ) :
    SP (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω a ℓ = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false]
  intro hc
  have h1 := ((Pool.P0062.mem_level (E n NE) (Ctrue (B := B) ℓs) θ R K (Pool.P0062.levPR L)
    (ωs := Pool.P0063.ωsOf (E n NE) K ω) (φ := Pool.P0063.φOf K ω) a).2 ℓ hc).2
  have h2 := Pool.P0071.lvl_le (L := L) (E n NE c) a
  omega

/-- Small pools and small samples make every epoch `Good` (with `Ns = (L+2)·S`). -/
theorem good_of (ω : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool) (S s0 : ℕ) (hs0 : s0 ≤ S)
    (hS : ∀ a ≤ NE, ∀ ℓ, ((pools (E n NE) (Ctrue (B := B) ℓs) θ R K (Pool.P0062.levPR L)
      (Pool.P0063.ωsOf (E n NE) K ω) (Pool.P0063.φOf K ω) a ℓ).card : ℝ) ≤ S)
    (hs : ∀ a < NE, (newAt (E n NE) (Pool.P0063.ωsOf (E n NE) K ω) a).card ≤ s0) :
    ∀ a < NE, Good (B := B) (R := R) ((L + 2) * S) θ (Pool.P0062.levPR L) ℓs ω a := by
  intro a ha
  refine ⟨fun ℓ hℓ => SP_empty_high θ ℓs ω a ℓ hℓ, ?_⟩
  have hlev : ∀ ℓ : Fin (L + 1 + 1), (SP (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω a ℓ).card ≤ S := by
    intro ℓ
    show (Function.update (pools (E n NE) _ θ R K _ _ _ a) 0 _ (ℓ : ℕ)).card ≤ S
    by_cases h0 : (ℓ : ℕ) = 0
    · rw [h0, Function.update_self, pools_zero_level, Finset.empty_union]
      exact (hs a ha).trans hs0
    · rw [Function.update_of_ne h0]
      exact_mod_cast hS a ha.le ℓ
  calc _ ≤ ∑ ℓ : Fin (L + 1 + 1), (SP (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω a ℓ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ℓ : Fin (L + 1 + 1), S := Finset.sum_le_sum fun ℓ _ => hlev ℓ
    _ = (L + 2) * S := by simp

end Levels


section Cost

variable (θ η : ℝ) (ℓs : LossSeq n)

theorem hedgeLoss_le_B {ι : Type} [DecidableEq ι] (P : Finset ι) (hP : P.Nonempty) (B' : ℕ) (x : ℕ → ι → ℝ)
    (hx0 : ∀ r j, 0 ≤ x r j) (hx1 : ∀ r j, x r j ≤ 1) : Pool.P0061.hedgeLoss P η B' x ≤ B' := by
  have : Nonempty P := ⟨⟨hP.choose, hP.choose_spec⟩⟩
  unfold Pool.P0061.hedgeLoss
  calc ∑ r ∈ range B', ∑ j : P, Pool.P0009.prob (fun _ => (1 : ℝ)) η (fun r (j : P) => x r j.1) r j * x r j.1
      ≤ ∑ r ∈ range B', ∑ j : P, Pool.P0009.prob (fun _ => (1 : ℝ)) η (fun r (j : P) => x r j.1) r j := by
        apply Finset.sum_le_sum; intro r _; apply Finset.sum_le_sum; intro j _
        have h0 := Pool.P0009.prob_nonneg (q := fun _ : P => (1 : ℝ)) (η := η) (fun _ => one_pos)
          (fun r (j : P) => x r j.1) r j
        calc _ ≤ Pool.P0009.prob (fun _ => (1 : ℝ)) η (fun r (j : P) => x r j.1) r j * 1 :=
              mul_le_mul_of_nonneg_left (hx1 r j.1) h0
          _ = _ := mul_one _
    _ = B' := by
        rw [Finset.sum_congr rfl fun r _ => Pool.P0009.sum_prob (fun _ => one_pos) _ r]
        simp

theorem xa_mem (a r : ℕ) (j : Cp n NE) : 0 ≤ Pool.P0084.xa (B := B) ℓs a r j ∧ Pool.P0084.xa (B := B) ℓs a r j ≤ 1 := by
  unfold Pool.P0084.xa
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast lv_le_one ℓs _ _⟩

theorem cost_nonneg (lev : ℕ → ℕ) (ω : Pool.P0063.Slot NE L K → Cp n NE → Bool) (a : ℕ) :
    0 ≤ Pool.P0084.cost (B := B) (R := R) θ η lev ℓs ω a := by
  classical
  unfold Pool.P0084.cost
  split_ifs with h
  · have : Nonempty (Pool.P0084.poolOf (B := B) (R := R) θ lev ℓs ω a) := ⟨⟨h.choose, h.choose_spec⟩⟩
    unfold Pool.P0061.hedgeLoss
    apply Finset.sum_nonneg; intro r _; apply Finset.sum_nonneg; intro j _
    exact mul_nonneg (Pool.P0009.prob_nonneg (fun _ => one_pos) _ r j) (xa_mem ℓs a r j.1).1
  · exact Nat.cast_nonneg _

theorem cost_le_B (lev : ℕ → ℕ) (ω : Pool.P0063.Slot NE L K → Cp n NE → Bool) (a : ℕ) :
    Pool.P0084.cost (B := B) (R := R) θ η lev ℓs ω a ≤ B := by
  classical
  unfold Pool.P0084.cost
  split_ifs with h
  · exact hedgeLoss_le_B η _ h B _ (fun r j => (xa_mem ℓs a r j).1) (fun r j => (xa_mem ℓs a r j).2)
  · exact le_rfl

/-- **The epoch cost is within `log (NE·n)/η + ηB/2` of every start-pool copy.** -/
theorem cost_le_member (hη : 0 < η) (ω : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool) (a ℓ : ℕ) (f : Cp n NE)
    (hf : f ∈ SP (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω a ℓ) :
    Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs ω a ≤
      epL (B := B) ℓs a f + (Real.log (NE * n) / η + η / 2 * B) := by
  classical
  have hℓ : ℓ < L + 1 + 1 := by
    by_contra h; push Not at h
    rw [SP_empty_high θ ℓs ω a ℓ h] at hf; simp at hf
  have hfP : f ∈ Pool.P0084.poolOf (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω a :=
    Finset.mem_biUnion.mpr ⟨⟨ℓ, hℓ⟩, Finset.mem_univ _, hf⟩
  have hne : (Pool.P0084.poolOf (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω a).Nonempty := ⟨f, hfP⟩
  unfold Pool.P0084.cost
  rw [if_pos hne]
  refine (Pool.P0061.hedgeLoss_le _ hη B _ (fun r j => (xa_mem ℓs a r j).1) (fun r j => (xa_mem ℓs a r j).2) hfP).trans ?_
  have hsum : ∑ r ∈ range B, Pool.P0084.xa (B := B) ℓs a r f = epL (B := B) ℓs a f := rfl
  rw [hsum, add_assoc]
  have hcard : ((Pool.P0084.poolOf (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω a).card : ℝ) ≤ NE * n := by
    have := Finset.card_le_univ (Pool.P0084.poolOf (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω a)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hpos : (0 : ℝ) < (Pool.P0084.poolOf (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω a).card := by
    exact_mod_cast hne.card_pos
  have := div_le_div_of_nonneg_right (Real.log_le_log hpos hcard) hη.le
  linarith

end Cost


section Restrict

/-- Pools read the filter coins only at levels `≤ lev a`. -/
theorem pools_congr_lev {ι : Type} [LinearOrder ι] [Fintype ι] (E' : ι → ℕ) (C : ι → ℕ → ℝ) (θ : ℝ) (R K : ℕ)
    (lev : ℕ → ℕ) (ωs : ι → Bool) (φ φ' : ℕ → ℕ → Fin K → ι → Bool) (h : ∀ a ℓ, ℓ ≤ lev a → φ a ℓ = φ' a ℓ) :
    ∀ a, pools E' C θ R K lev ωs φ a = pools E' C θ R K lev ωs φ' a := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [pools]
    rw [ih]
    exact Pool.P0063.mergeUpTo_congr E' C θ R K φ φ' a (lev a) (fun ℓ hℓ => h a ℓ hℓ) _

/-- Extend a level-`0..L` array by `false` filter coins at level `L+1`. -/
def extA (ω : Pool.P0063.Slot NE L K → Cp n NE → Bool) : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool
  | Sum.inl a, c => ω (Sum.inl a) c
  | Sum.inr (a, ℓ, k), c => if h : ℓ.1 < L + 1 then ω (Sum.inr (a, ⟨ℓ.1, h⟩, k)) c else false

/-- Restrict a level-`0..L+1` array to levels `0..L`. -/
def resA (ω : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool) : Pool.P0063.Slot NE L K → Cp n NE → Bool
  | Sum.inl a, c => ω (Sum.inl a) c
  | Sum.inr (a, ℓ, k), c => ω (Sum.inr (a, ℓ.castSucc, k)) c

theorem ωsOf_extA (ω : Pool.P0063.Slot NE L K → Cp n NE → Bool) :
    Pool.P0063.ωsOf (E n NE) K (extA ω) = Pool.P0063.ωsOf (E n NE) K ω := by
  funext c; unfold Pool.P0063.ωsOf; split_ifs <;> rfl

theorem φOf_extA (ω : Pool.P0063.Slot NE L K → Cp n NE → Bool) (a ℓ : ℕ) (hℓ : ℓ ≤ L) :
    Pool.P0063.φOf K (extA ω) a ℓ = Pool.P0063.φOf K ω a ℓ := by
  funext k c
  unfold Pool.P0063.φOf
  by_cases ha : a < NE
  · rw [dif_pos ⟨ha, by omega⟩, dif_pos ⟨ha, by omega⟩]
    simp [extA, show ℓ < L + 1 by omega]
  · rw [dif_neg (fun h => ha h.1), dif_neg (fun h => ha h.1)]

theorem ωsOf_extA_resA (ω : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool) :
    Pool.P0063.ωsOf (E n NE) K (extA (resA ω)) = Pool.P0063.ωsOf (E n NE) K ω := by
  funext c; unfold Pool.P0063.ωsOf; split_ifs <;> rfl

theorem φOf_extA_resA (ω : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool) (a ℓ : ℕ) (hℓ : ℓ ≤ L) :
    Pool.P0063.φOf K (extA (resA ω)) a ℓ = Pool.P0063.φOf K ω a ℓ := by
  funext k c
  unfold Pool.P0063.φOf
  by_cases ha : a < NE
  · rw [dif_pos ⟨ha, by omega⟩, dif_pos ⟨ha, by omega⟩]
    simp [extA, resA, show ℓ < L + 1 by omega]
  · rw [dif_neg (fun h => ha h.1), dif_neg (fun h => ha h.1)]

/-- Embedding of the level-`0..L` coordinates into the level-`0..L+1` array. -/
def emb : Pool.P0063.Slot NE L K × Cp n NE → Pool.P0063.Slot NE (L + 1) K × Cp n NE
  | (Sum.inl a, c) => (Sum.inl a, c)
  | (Sum.inr (a, ℓ, k), c) => (Sum.inr (a, ℓ.castSucc, k), c)

theorem emb_inj : Function.Injective (emb (n := n) (NE := NE) (L := L) (K := K)) := by
  rintro ⟨s, c⟩ ⟨s', c'⟩ h
  rcases s with a | ⟨a, ℓ, k⟩ <;> rcases s' with a' | ⟨a', ℓ', k'⟩ <;>
    simp only [emb, Prod.mk.injEq, reduceCtorEq, false_and, Sum.inl.injEq, Sum.inr.injEq] at h
  · rw [h.1, h.2]
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    rw [h1, Fin.castSucc_injective _ h2, h3, h4]

/-- **Dropping the unused level** preserves the law of everything read through `resA`. -/
theorem sum_bw2_resA {ps q : ℝ} (G : (Pool.P0063.Slot NE L K → Cp n NE → Bool) → ℝ) :
    ∑ ω : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω * G (resA ω) =
      ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' * G ω' := by
  classical
  have h1 : ∑ ω : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω * G (resA ω) =
      ∑ y : Pool.P0063.Slot NE (L + 1) K × Cp n NE → Bool,
        bw (fun sc => Pool.P0063.qOf K ps q sc.1 sc.2) y * G (fun s c => y (emb (s, c))) := by
    refine Fintype.sum_equiv (Equiv.curry _ _ Bool).symm _ _ ?_
    intro ω
    rw [Pool.P0084.bw2_eq_bw]
    congr 2
    funext s c
    rcases s with a | ⟨a, ℓ, k⟩ <;> rfl
  rw [h1]
  refine (Pool.P0084.sum_bw_comp _ emb emb_inj (fun y' => G (fun s c => y' (s, c)))).trans ?_
  refine Fintype.sum_equiv (Equiv.curry _ _ Bool) _ _ ?_
  intro y'
  rw [Pool.P0084.bw2_eq_bw]
  congr 1
  unfold bw
  apply Fintype.prod_congr; intro sc
  rcases sc with ⟨a | ⟨a, ℓ, k⟩, c⟩ <;> rfl

end Restrict


section Main

open Classical

variable (θ η : ℝ) (ℓ : LossSeq n)

/-- Start pools depend on the array only through the sampling coins and the filter coins at levels `≤ L`. -/
theorem SP_congr (ω₁ ω₂ : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool) (ℓs : LossSeq n)
    (hs : Pool.P0063.ωsOf (E n NE) K ω₁ = Pool.P0063.ωsOf (E n NE) K ω₂)
    (hφ : ∀ a ℓ, ℓ ≤ L → Pool.P0063.φOf K ω₁ a ℓ = Pool.P0063.φOf K ω₂ a ℓ) (a : ℕ) :
    SP (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω₁ a = SP (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω₂ a := by
  show beforeMerge (E n NE) _ θ R K _ _ _ a 0 = beforeMerge (E n NE) _ θ R K _ _ _ a 0
  simp only [beforeMerge]
  rw [hs, pools_congr_lev (E n NE) _ θ R K _ _ _ _
    (fun a' ℓ' h => hφ a' ℓ' (h.trans (Pool.P0062.levPR_le L a'))) a]

theorem pools_extA (ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool) (ℓs : LossSeq n) (a : ℕ) :
    pools (E n NE) (Ctrue (B := B) ℓs) θ R K (Pool.P0062.levPR L) (Pool.P0063.ωsOf (E n NE) K (extA ω'))
      (Pool.P0063.φOf K (extA ω')) a =
    pools (E n NE) (Ctrue (B := B) ℓs) θ R K (Pool.P0062.levPR L) (Pool.P0063.ωsOf (E n NE) K ω')
      (Pool.P0063.φOf K ω') a := by
  rw [ωsOf_extA]
  exact pools_congr_lev (E n NE) _ θ R K _ _ _ _
    (fun a' ℓ' h => φOf_extA ω' a' ℓ' (h.trans (Pool.P0062.levPR_le L a'))) a

/-- Per-epoch loss of arm `i` on the shifted sequence. -/
noncomputable def gL (ℓs : LossSeq n) (i : Fin n) (u : ℕ) : ℝ := ∑ r ∈ range B, (lv ℓs (u * B + r) i : ℝ)

theorem gL_nonneg (ℓs : LossSeq n) (i : Fin n) (u : ℕ) : 0 ≤ gL (B := B) ℓs i u :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem gL_le (ℓs : LossSeq n) (i : Fin n) (u : ℕ) : gL (B := B) ℓs i u ≤ B := by
  unfold gL
  calc _ ≤ ∑ _r ∈ range B, (1 : ℝ) := Finset.sum_le_sum fun r _ => by exact_mod_cast lv_le_one ℓs _ _
    _ = B := by simp

theorem cumLoss_ge (i : Fin n) :
    ∑ u ∈ range NE, gL (B := B) (fun u => ℓ (u + 1)) i u ≤ cumLoss ℓ (NE * B + 1) i := by
  unfold cumLoss gL
  rw [Finset.sum_range_succ']
  have h := Pool.P0084.sum_range_regroup (B := B) (fun t => ((lv (fun u => ℓ (u + 1)) t i : ℕ) : ℝ)) NE
  have h2 : ∑ t ∈ range (NE * B), ((ℓ (t + 1) i).toNat : ℝ) =
      ∑ t ∈ range (NE * B), ((lv (fun u => ℓ (u + 1)) t i : ℕ) : ℝ) := rfl
  have : (0 : ℝ) ≤ ((ℓ 0 i).toNat : ℝ) := Nat.cast_nonneg _
  rw [h2, h]
  linarith

theorem arm_cp (a : Fin NE) (i : Fin n) : arm n NE (Pool.P0071.cp a i) = i := by
  apply Fin.ext
  simp only [arm, Pool.P0071.cp]
  rw [Nat.mul_add_mod_of_lt i.2]

end Main


section Final

open Classical

variable (θ η : ℝ)

theorem Ψ_congr (Ns : ℕ) (ℓs : LossSeq n) (ω₁ ω₂ : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool)
    (h : SP (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω₁ = SP (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs ω₂) :
    Pool.P0084.Ψ (B := B) (R := R) Ns θ η (Pool.P0062.levPR L) ℓs ω₁ =
      Pool.P0084.Ψ (B := B) (R := R) Ns θ η (Pool.P0062.levPR L) ℓs ω₂ := by
  unfold Pool.P0084.Ψ Good Pool.P0084.cost Pool.P0084.poolOf
  rw [h]

/-- The bad event on P0063's array: some sub-pool exceeds `S`, or some epoch samples more than `s0` copies. -/
def Bad (ℓs : LossSeq n) (R : ℕ) (S s0 : ℕ) (ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool) : Prop :=
  ¬ ((∀ a ≤ NE, ∀ j, ((pools (E n NE) (Ctrue (B := B) ℓs) θ R K (Pool.P0062.levPR L)
      (Pool.P0063.ωsOf (E n NE) K ω') (Pool.P0063.φOf K ω') a j).card : ℝ) ≤ S) ∧
    ∀ a < NE, (newAt (E n NE) (Pool.P0063.ωsOf (E n NE) K ω') a).card ≤ s0)

/-- Pointwise: the machine's cost minus the comparator is at most P0071's learner sum plus `2·NE·B` on bad runs. -/
theorem Ψ_sub_le (ℓs : LossSeq n) (S s0 : ℕ) (hs0 : s0 ≤ S) (i : Fin n)
    (ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool) :
    Pool.P0084.Ψ (B := B) (R := R) ((L + 2) * S) θ η (Pool.P0062.levPR L) ℓs (extA ω') -
        ∑ u ∈ range NE, gL (B := B) ℓs i u ≤
      ∑ u ∈ range NE, (Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA ω') u -
          gL (B := B) ℓs i u) +
        2 * NE * B * (if Bad (B := B) θ ℓs R S s0 ω' then 1 else 0) := by
  have hc0 : ∀ u, 0 ≤ Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA ω') u :=
    fun u => cost_nonneg θ η ℓs _ _ u
  have hcB : ∀ u, Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA ω') u ≤ B :=
    fun u => cost_le_B θ η ℓs _ _ u
  have hgB : ∑ u ∈ range NE, gL (B := B) ℓs i u ≤ NE * B := by
    calc _ ≤ ∑ _u ∈ range NE, (B : ℝ) := Finset.sum_le_sum fun u _ => gL_le ℓs i u
      _ = NE * B := by simp
  have hsc : 0 ≤ ∑ u ∈ range NE, Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA ω') u :=
    Finset.sum_nonneg fun u _ => hc0 u
  have hscB : ∑ u ∈ range NE, Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA ω') u ≤ NE * B := by
    calc _ ≤ ∑ _u ∈ range NE, (B : ℝ) := Finset.sum_le_sum fun u _ => hcB u
      _ = NE * B := by simp
  have hg0 : 0 ≤ ∑ u ∈ range NE, gL (B := B) ℓs i u := Finset.sum_nonneg fun u _ => gL_nonneg ℓs i u
  rw [Finset.sum_sub_distrib]
  by_cases hbad : Bad (B := B) θ ℓs R S s0 ω'
  · rw [if_pos hbad, mul_one]
    have hΨ : Pool.P0084.Ψ (B := B) (R := R) ((L + 2) * S) θ η (Pool.P0062.levPR L) ℓs (extA ω') ≤ NE * B := by
      unfold Pool.P0084.Ψ; split_ifs
      · exact hscB
      · exact le_rfl
    nlinarith
  · rw [if_neg hbad, mul_zero, add_zero]
    unfold Bad at hbad
    push Not at hbad
    obtain ⟨hS, hsm⟩ := hbad
    have hgood : ∀ a < NE, Good (B := B) (R := R) ((L + 2) * S) θ (Pool.P0062.levPR L) ℓs (extA ω') a := by
      apply good_of θ ℓs (extA ω') S s0 hs0
      · intro a ha j; rw [pools_extA]; exact hS a ha j
      · intro a ha; rw [ωsOf_extA]; exact hsm a ha
    unfold Pool.P0084.Ψ
    rw [if_pos hgood]

end Final


section Regret

open Classical

variable (θ η : ℝ)

theorem SP_extA_eq (ℓs : LossSeq n) (ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool) (a : ℕ) :
    SP (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs (extA ω') a =
      Pool.P0061.startPool (E n NE) (Ctrue (B := B) ℓs) θ R K (Pool.P0062.levPR L)
        (Pool.P0063.ωsOf (E n NE) K ω') (Pool.P0063.φOf K ω') a := by
  show beforeMerge (E n NE) _ θ R K _ _ _ a 0 = beforeMerge (E n NE) _ θ R K _ _ _ a 0
  simp only [beforeMerge]
  rw [pools_extA, ωsOf_extA]

/-- **Expected regret of the K-query pool learner** (`mach` of P0078 with `Ns = (L+2)·S` queries, levels `0..L+1`,
Peng–Rubinstein's schedule `levPR L`) over `NE·B + 1` days, against every loss sequence. -/
theorem regret_le (hB : 0 < B) (hθ : 0 ≤ θ) (hη : 0 < η) {ps q : ℝ} (hps0 : 0 < ps) (hps1 : ps ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (S s0 : ℕ) (hs0 : s0 ≤ S) (ℓ : LossSeq n) :
    (mach (n := n) (NE := NE) (B := B) (Lt := L + 1) (K := K) (R := R) ((L + 2) * S) θ η (Pool.P0062.levPR L)
        ⟨hps0.le, hps1⟩ ⟨hq0, hq1.le⟩).toQ.regret ℓ (NE * B + 1) ≤
      1 + (θ + (Real.log (NE * n) / η + η / 2 * B)) * NE +
        B * (((L + 2) * (S + 1) : ℕ) / (ps * (1 - q) ^ (K * (2 * L + NE / 2 ^ L + 1)))) +
        3 * NE * B * ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' *
          (if Bad (B := B) θ (fun u => ℓ (u + 1)) R S s0 ω' then 1 else 0) := by
  set ℓs : LossSeq n := fun u => ℓ (u + 1) with hℓs
  set Rh := Real.log (NE * n) / η + η / 2 * B
  set Pbad := ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' *
    (if Bad (B := B) θ ℓs R S s0 ω' then 1 else 0)
  have hq01 : ∀ s c, 0 ≤ Pool.P0063.qOf (ι := Cp n NE) (NE := NE) (Lt := L) K ps q s c ∧
      Pool.P0063.qOf (ι := Cp n NE) (NE := NE) (Lt := L) K ps q s c ≤ 1 := by
    intro s c; cases s <;> simp [Pool.P0063.qOf] <;> constructor <;> linarith
  have hw : ∀ ω', 0 ≤ bw2 (Pool.P0063.qOf (ι := Cp n NE) (NE := NE) (Lt := L) K ps q) ω' := fun ω' =>
    Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun c _ => by
      split_ifs
      · exact (hq01 s c).1
      · linarith [(hq01 s c).2]
  -- step 1: expected loss
  have hloss := Pool.P0084.sum_expLoss_le (n := n) (NE := NE) (B := B) (Lt := L + 1) (K := K) (R := R)
    ((L + 2) * S) θ η (Pool.P0062.levPR L) ⟨hps0.le, hps1⟩ ⟨hq0, hq1.le⟩ hB
    (fun a _ => by have := Pool.P0062.levPR_le L a; omega) ℓ
  -- step 2: drop the unused coin level
  have hdrop : ∑ ω : Pool.P0063.Slot NE (L + 1) K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω *
      Pool.P0084.Ψ (B := B) (R := R) ((L + 2) * S) θ η (Pool.P0062.levPR L) ℓs ω =
      ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' *
      Pool.P0084.Ψ (B := B) (R := R) ((L + 2) * S) θ η (Pool.P0062.levPR L) ℓs (extA ω') := by
    rw [← sum_bw2_resA (fun ω' => Pool.P0084.Ψ (B := B) (R := R) ((L + 2) * S) θ η (Pool.P0062.levPR L) ℓs
      (extA ω'))]
    apply Finset.sum_congr rfl; intro ω _
    congr 1
    apply Ψ_congr
    funext a
    exact SP_congr θ _ _ ℓs (ωsOf_extA_resA ω).symm (fun a' j hj => (φOf_extA_resA ω a' j hj).symm) a
  -- step 3: P0071's assembly
  have hRh0 : 0 ≤ Rh := by
    have hlog : 0 ≤ Real.log (NE * n) := by
      rcases Nat.eq_zero_or_pos NE with h | h
      · simp [h]
      · apply Real.log_nonneg
        have : (1 : ℝ) ≤ NE := by exact_mod_cast h
        have : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
        nlinarith
    positivity
  have h71 : ∀ i : Fin n, ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' *
      ∑ u ∈ range NE, (Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA ω') u -
        gL (B := B) ℓs i u) ≤
      (θ + Rh) * NE + B * (((L + 2) * (S + 1) : ℕ) / (ps * (1 - q) ^ (K * (2 * L + NE / 2 ^ L + 1)))) +
        B * NE * Pbad := by
    intro i
    have hE := Pool.P0071.expected_bound (n := n) (NE := NE) (L := L) (K := K) θ R (epL (B := B) ℓs) i
      (gL (B := B) ℓs i)
      (fun ω u => Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA (Function.curry ω)) u)
      Rh B S hθ hRh0 (Nat.cast_nonneg _)
      (fun u a => by unfold epL gL; rw [arm_cp]) hps0 hps1 hq0 hq1
      (fun ω u f hf => by
        obtain ⟨j, hj⟩ := hf
        have hj' : f ∈ SP (B := B) (R := R) θ (Pool.P0062.levPR L) ℓs (extA (Function.curry ω)) u j := by
          rw [SP_extA_eq]; exact hj
        exact cost_le_member θ η ℓs hη _ u j f hj')
      (fun ω u => by
        have h1 := cost_le_B θ η ℓs (Pool.P0062.levPR L) (extA (Function.curry ω)) u (B := B) (R := R)
        have h2 := gL_nonneg (B := B) ℓs i u
        linarith)
    rw [Pool.P0071.notGood_eq] at hE
    have hlhs : ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' *
        ∑ u ∈ range NE, (Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA ω') u -
          gL (B := B) ℓs i u) =
        ∑ ω : Pool.P0071.J n NE L K → Bool, Pool.P0048.wtv (Pool.P0071.pJ ps q) ω *
          ∑ u ∈ range NE, (Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs
            (extA (Function.curry ω)) u - gL (B := B) ℓs i u) := by
      refine Fintype.sum_equiv (Equiv.curry _ _ Bool).symm _ _ ?_
      intro ω'
      show _ = Pool.P0048.wtv (Pool.P0071.pJ ps q) (Function.uncurry ω') * _
      rw [Pool.P0071.wtv_uncurry]
      rfl
    rw [hlhs]
    refine hE.trans ?_
    have hmono : ∑ ω2 : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω2 *
        (if ∀ a ≤ NE, ∀ j, ((pools (Pool.P0071.ent n NE) (Pool.P0061.cumL (epL (B := B) ℓs)) θ R K
          (Pool.P0062.levPR L) (Pool.P0063.ωsOf (Pool.P0071.ent n NE) K ω2) (Pool.P0063.φOf K ω2) a j).card : ℝ) ≤ S
          then 0 else 1) ≤ Pbad := by
      apply Finset.sum_le_sum; intro ω2 _
      apply mul_le_mul_of_nonneg_left _ (hw ω2)
      by_cases h1 : ∀ a ≤ NE, ∀ j, ((pools (Pool.P0071.ent n NE) (Pool.P0061.cumL (epL (B := B) ℓs)) θ R K
          (Pool.P0062.levPR L) (Pool.P0063.ωsOf (Pool.P0071.ent n NE) K ω2) (Pool.P0063.φOf K ω2) a j).card : ℝ) ≤ S
      · rw [if_pos h1]; split_ifs <;> norm_num
      · rw [if_neg h1]
        have hb : Bad (B := B) θ ℓs R S s0 ω2 := fun hh => h1 hh.1
        rw [if_pos hb]
    have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ B * NE)
    linarith
  -- combine
  unfold QMachine.regret
  have hsum1 : ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' = 1 := sum_bw2 _
  have key : ∀ i : Fin n, ∑ t ∈ range (NE * B + 1), (mach (n := n) (NE := NE) (B := B) (Lt := L + 1) (K := K) (R := R)
      ((L + 2) * S) θ η (Pool.P0062.levPR L) ⟨hps0.le, hps1⟩ ⟨hq0, hq1.le⟩).toQ.expLoss ℓ t - cumLoss ℓ (NE * B + 1) i ≤
      1 + (θ + Rh) * NE + B * (((L + 2) * (S + 1) : ℕ) / (ps * (1 - q) ^ (K * (2 * L + NE / 2 ^ L + 1)))) +
        3 * NE * B * Pbad := by
    intro i
    have hcum := cumLoss_ge (NE := NE) (B := B) ℓ i
    have hpt : ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' *
        Pool.P0084.Ψ (B := B) (R := R) ((L + 2) * S) θ η (Pool.P0062.levPR L) ℓs (extA ω') -
        ∑ u ∈ range NE, gL (B := B) ℓs i u ≤
        ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' *
          (∑ u ∈ range NE, (Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA ω') u -
            gL (B := B) ℓs i u) + 2 * NE * B * (if Bad (B := B) θ ℓs R S s0 ω' then 1 else 0)) := by
      have : ∑ u ∈ range NE, gL (B := B) ℓs i u =
          ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' *
            ∑ u ∈ range NE, gL (B := B) ℓs i u := by rw [← Finset.sum_mul, hsum1, one_mul]
      rw [this, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro ω' _
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (Ψ_sub_le θ η ℓs S s0 hs0 i ω') (hw ω')
    have hsplit : ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' *
          (∑ u ∈ range NE, (Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA ω') u -
            gL (B := B) ℓs i u) + 2 * NE * B * (if Bad (B := B) θ ℓs R S s0 ω' then 1 else 0)) =
        ∑ ω' : Pool.P0063.Slot NE L K → Cp n NE → Bool, bw2 (Pool.P0063.qOf K ps q) ω' *
          ∑ u ∈ range NE, (Pool.P0084.cost (B := B) (R := R) θ η (Pool.P0062.levPR L) ℓs (extA ω') u -
            gL (B := B) ℓs i u) + 2 * NE * B * Pbad := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [Pbad, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω' _; ring
    have h7 := h71 i
    rw [hdrop] at hloss
    linarith
  have hne : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hbest : ∑ t ∈ range (NE * B + 1), (mach (n := n) (NE := NE) (B := B) (Lt := L + 1) (K := K) (R := R)
      ((L + 2) * S) θ η (Pool.P0062.levPR L) ⟨hps0.le, hps1⟩ ⟨hq0, hq1.le⟩).toQ.expLoss ℓ t -
      (1 + (θ + Rh) * NE + B * (((L + 2) * (S + 1) : ℕ) / (ps * (1 - q) ^ (K * (2 * L + NE / 2 ^ L + 1)))) +
        3 * NE * B * Pbad) ≤ bestLoss ℓ (NE * B + 1) := by
    unfold bestLoss
    apply le_ciInf
    intro i
    have := key i
    linarith
  linarith

end Regret

section Concrete

open Real Pool.P0079

open Classical

variable {n : ℕ} [NeZero n]

/-- **The bad event (a large sub-pool or a large sample) has small probability** under P0079's parameters. -/
theorem pbad_le (NE Bd : ℕ) (ℓs : LossSeq n) :
    ∑ ω' : Pool.P0063.Slot NE (Lp NE) (Kp NE Bd) → Cp n NE → Bool,
        bw2 (Pool.P0063.qOf (Kp NE Bd) (1 / (n : ℝ)) (pp NE Bd)) ω' *
        (if Bad (B := Bd) (1 : ℝ) ℓs (Rp NE Bd) (Sp n NE Bd) (s0p NE) ω' then 1 else 0) ≤
      NE * exp (exp 1 - 2 - s0p NE) +
        NE * (Lp NE + 1) * Kp NE Bd * (2 * exp (-(3 * log ((NE * n : ℕ) + 1)))) := by
  have hn : 1 ≤ n := NeZero.pos n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hps0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hps1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hnR
  have hq0 := (pp_pos NE Bd).le
  have hρ := rho_half (Rp_pos NE Bd)
  have hS1 : M0p n NE Bd ≤ (Sp n NE Bd : ℝ) := by
    unfold Sp; push_cast; linarith [Nat.le_ceil (M0p n NE Bd), (Nat.cast_nonneg (s0p NE) : (0:ℝ) ≤ _)]
  have hS2 : (s0p NE : ℝ) ≤ (Sp n NE Bd : ℝ) := by
    unfold Sp; push_cast; linarith [Nat.le_ceil (M0p n NE Bd), M0p_nonneg n NE Bd]
  have hρS : (1 - 1 / (4 * (Rp NE Bd : ℕ) : ℝ)) ^ Kp NE Bd * (2 * (Sp n NE Bd : ℝ)) ≤ Sp n NE Bd := by
    unfold Kp; nlinarith [(Nat.cast_nonneg (Sp n NE Bd) : (0:ℝ) ≤ _)]
  have hρ0 : 0 ≤ (1 - 1 / (4 * (Rp NE Bd : ℕ) : ℝ)) ^ Kp NE Bd := by
    apply pow_nonneg
    have : (1 : ℝ) ≤ Rp NE Bd := by exact_mod_cast Rp_pos NE Bd
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hep0 : ∀ u (c : Cp n NE), 0 ≤ epL (B := Bd) ℓs u c := fun u c => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hep1 : ∀ u (c : Cp n NE), epL (B := Bd) ℓs u c ≤ Bd := by
    intro u c
    unfold epL
    calc _ ≤ ∑ _r ∈ range Bd, (1 : ℝ) := Finset.sum_le_sum fun r _ => by exact_mod_cast lv_le_one ℓs _ _
      _ = Bd := by simp
  have hprob := Pool.P0063.prob_not_goodRun (E n NE) (Ctrue (B := Bd) ℓs) (1 : ℝ) (Rp NE Bd) (Kp NE Bd)
    (Pool.P0062.levPR (Lp NE)) (M0p n NE Bd) (kkp n NE Bd) (NE := NE) (Lt := Lp NE) (ps := 1 / (n : ℝ))
    (p := pp NE Bd) ⟨hps0.le, hps1⟩ hq0 (pp_le_one NE Bd) (E_mono n NE) ((Bd : ℝ) * NE)
    (fun i a b hab hb => by
      unfold Ctrue
      rw [Pool.P0061.Lint_cumL _ i hab]
      refine ⟨sum_nonneg fun u _ => hep0 u i, ?_⟩
      calc ∑ u ∈ Ico a b, epL (B := Bd) ℓs u i ≤ ∑ u ∈ Ico a b, (Bd : ℝ) := sum_le_sum fun u _ => hep1 u i
        _ = (b - a : ℕ) * (Bd : ℝ) := by simp
        _ ≤ (Bd : ℝ) * NE := by
          rw [mul_comm]; apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast (by omega : b - a ≤ NE))
    (Rp_pos NE Bd) (Tmax_le NE Bd)
    (by unfold M0p; have := Rp_pos NE Bd; push_cast; nlinarith [(Nat.cast_nonneg (kkp n NE Bd) : (0:ℝ) ≤ _),
      Real.log_nonneg (show (1:ℝ) ≤ NE * n + 1 by have : (0:ℝ) ≤ NE * n := (by positivity); linarith)])
    (by unfold M0p; have := Rp_pos NE Bd; push_cast; nlinarith [
      Real.log_nonneg (show (1:ℝ) ≤ NE * n + 1 by have : (0:ℝ) ≤ NE * n := (by positivity); linarith)])
    (hp_cond NE Bd) (fun a _ => Pool.P0062.levPR_le _ a) (s0p NE) (exp (exp 1 - 2 - s0p NE))
    (fun a ha => by
      have h := Pool.P0063.sample_tail_le ⟨hps0.le, hps1⟩
        (univ.filter (fun c : Cp n NE => E n NE c = a)) (s0p NE)
      have hcard := card_ent n NE ha
      have hcard' : (univ.filter (fun c : Cp n NE => E n NE c = a)).card = n := hcard
      rw [hcard'] at h ⊢
      refine h.trans (le_of_eq ?_)
      congr 1
      field_simp
      ring)
  have hdelta := delta_le (N := Fintype.card (Cp n NE)) (L := Rp NE Bd) (k := kkp n NE Bd)
    (p := pp NE Bd) (M0 := M0p n NE Bd) (c := 3) (Rp_pos NE Bd) hq0 (pp_le_one NE Bd) ?_ ?_
  rotate_left
  · rw [Fintype.card_fin]
    have hk := Nat.le_ceil (((Rp NE Bd + 4) * log (NE * n + 1) + log (2 * Rp NE Bd)) / pp NE Bd)
    unfold kkp
    rw [div_le_iff₀ (pp_pos NE Bd)] at hk
    push_cast at hk ⊢
    nlinarith
  · rw [Fintype.card_fin]; unfold M0p; push_cast
    have := Rp_pos NE Bd
    nlinarith [(Nat.cast_nonneg (kkp n NE Bd) : (0:ℝ) ≤ _),
      Real.log_nonneg (show (1:ℝ) ≤ NE * n + 1 by have : (0:ℝ) ≤ NE * n := (by positivity); linarith)]
  rw [Fintype.card_fin] at hdelta hprob
  -- pointwise: bad ⇒ not a good run
  have hpt : ∀ ω' : Pool.P0063.Slot NE (Lp NE) (Kp NE Bd) → Cp n NE → Bool,
      (if Bad (B := Bd) (1 : ℝ) ℓs (Rp NE Bd) (Sp n NE Bd) (s0p NE) ω' then (1 : ℝ) else 0) ≤
      if GoodRun (E n NE) (Ctrue (B := Bd) ℓs) 1 (Rp NE Bd) (Kp NE Bd) (Pool.P0062.levPR (Lp NE))
        (Pool.P0063.ωsOf (E n NE) (Kp NE Bd) ω') (Pool.P0063.φOf (Kp NE Bd) ω') NE (s0p NE) (M0p n NE Bd)
        ((1 - 1 / (4 * (Rp NE Bd : ℕ) : ℝ)) ^ Kp NE Bd) then 0 else 1 := by
    intro ω'
    by_cases hg : GoodRun (E n NE) (Ctrue (B := Bd) ℓs) 1 (Rp NE Bd) (Kp NE Bd) (Pool.P0062.levPR (Lp NE))
        (Pool.P0063.ωsOf (E n NE) (Kp NE Bd) ω') (Pool.P0063.φOf (Kp NE Bd) ω') NE (s0p NE) (M0p n NE Bd)
        ((1 - 1 / (4 * (Rp NE Bd : ℕ) : ℝ)) ^ Kp NE Bd)
    · have hnb : ¬ Bad (B := Bd) (1 : ℝ) ℓs (Rp NE Bd) (Sp n NE Bd) (s0p NE) ω' := by
        intro hb
        apply hb
        refine ⟨fun a ha j => ?_, fun a ha => hg.1 a ha⟩
        exact pools_card_le (E n NE) _ 1 (Rp NE Bd) (Kp NE Bd) _ _ _ NE (s0p NE) (M0p n NE Bd) _
          (Sp n NE Bd) hρ0 hg hS1 hS2 hρS a ha j
      rw [if_neg hnb, if_pos hg]
    · rw [if_neg hg]; split_ifs <;> norm_num
  have hw : ∀ ω' : Pool.P0063.Slot NE (Lp NE) (Kp NE Bd) → Cp n NE → Bool,
      0 ≤ bw2 (Pool.P0063.qOf (Kp NE Bd) (1 / (n : ℝ)) (pp NE Bd)) ω' := fun ω' =>
    Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun c _ => by
      cases s <;> simp only [Pool.P0063.qOf] <;> split_ifs <;> linarith [pp_le_one NE Bd]
  refine (Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hpt ω') (hw ω')).trans
    (hprob.trans ?_)
  have hd : (NE : ℝ) * (Lp NE + 1) * (Kp NE Bd) * Pool.P0042.delta (NE * n) (pp NE Bd) (Rp NE Bd) (kkp n NE Bd)
      (M0p n NE Bd) ≤ NE * (Lp NE + 1) * Kp NE Bd * (2 * exp (-(3 * log ((NE * n : ℕ) + 1)))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast at hdelta ⊢
    exact hdelta
  push_cast at hd ⊢
  linarith


end Concrete


section Final

open Real Pool.P0079

theorem ps_mem (n : ℕ) [NeZero n] : 0 ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  exact ⟨by positivity, by rw [div_le_one (by positivity)]; exact this⟩

theorem pp_lt_one (NE Bd : ℕ) : pp NE Bd < 1 := by
  have h := hp_cond NE Bd
  have hR : (1 : ℝ) ≤ Rp NE Bd := by exact_mod_cast Rp_pos NE Bd
  have he : (1 : ℝ) < exp 1 - 1 := by linarith [exp_one_gt_d9]
  have h2 : 1 / (32 * (Rp NE Bd : ℝ)) ≤ 1 / 32 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  nlinarith [pp_pos NE Bd]

/-- **Expected regret of the K-query Peng–Rubinstein machine with concrete polylog parameters** (P0078's `mach`
with P0079's recipe: `ps = 1/n`, filter probability `pp`, levels `0..Lp+1`, `Kp` merge iterations, chain length
`Rp`, sub-pool cap `Sp`, `Ns = (Lp+2)·Sp` queries per day), over `NE·B + 1` days, on every loss sequence. -/
theorem regret_concrete {n : ℕ} [NeZero n] (NE B : ℕ) (hB : 0 < B) {η : ℝ} (hη : 0 < η) (ℓ : LossSeq n) :
    (mach (n := n) (NE := NE) (B := B) (Lt := Lp NE + 1) (K := Kp NE B) (R := Rp NE B)
        ((Lp NE + 2) * Sp n NE B) 1 η (Pool.P0062.levPR (Lp NE)) (ps_mem n)
        ⟨(pp_pos NE B).le, pp_le_one NE B⟩).toQ.regret ℓ (NE * B + 1) ≤
      1 + (1 + (Real.log (NE * n) / η + η / 2 * B)) * NE + 2 * n * B * ((Lp NE + 2) * (Sp n NE B + 1) : ℕ) +
        3 * NE * B * (NE * exp (exp 1 - 2 - s0p NE) +
          NE * (Lp NE + 1) * Kp NE B * (2 * exp (-(3 * log ((NE * n : ℕ) + 1))))) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hps0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hS : s0p NE ≤ Sp n NE B := by unfold Sp; omega
  have h := regret_le (n := n) (NE := NE) (B := B) (L := Lp NE) (K := Kp NE B) (R := Rp NE B) (1 : ℝ) η hB
    zero_le_one hη hps0 (ps_mem n).2 (pp_pos NE B).le (pp_lt_one NE B) (Sp n NE B) (s0p NE) hS ℓ
  have hbad := pbad_le (n := n) NE B (fun u => ℓ (u + 1))
  -- the fraction
  have hpi := pi_ge n NE B (ps := 1 / (n : ℝ)) hps0.le
  set ppi := 1 / (n : ℝ) * (1 - pp NE B) ^ (Kp NE B * (2 * Lp NE + NE / 2 ^ Lp NE + 1))
  have hppos : 0 < ppi := lt_of_lt_of_le (by positivity) hpi
  have hfrac : (((Lp NE + 2) * (Sp n NE B + 1) : ℕ) : ℝ) / ppi ≤
      2 * n * (((Lp NE + 2) * (Sp n NE B + 1) : ℕ) : ℝ) := by
    rw [div_le_iff₀ hppos]
    have : 1 / (2 * (n : ℝ)) ≤ ppi := by
      calc 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) / 2 := by ring
        _ ≤ ppi := hpi
    have h0 : (0 : ℝ) ≤ (((Lp NE + 2) * (Sp n NE B + 1) : ℕ) : ℝ) := by positivity
    calc (((Lp NE + 2) * (Sp n NE B + 1) : ℕ) : ℝ)
        = 2 * n * (((Lp NE + 2) * (Sp n NE B + 1) : ℕ) : ℝ) * (1 / (2 * (n : ℝ))) := by field_simp
      _ ≤ 2 * n * (((Lp NE + 2) * (Sp n NE B + 1) : ℕ) : ℝ) * ppi :=
          mul_le_mul_of_nonneg_left this (by positivity)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hfrac hB0
  have h2 := mul_le_mul_of_nonneg_left hbad (show (0 : ℝ) ≤ 3 * NE * B by positivity)
  have hmach : (mach (n := n) (NE := NE) (B := B) (Lt := Lp NE + 1) (K := Kp NE B) (R := Rp NE B)
        ((Lp NE + 2) * Sp n NE B) 1 η (Pool.P0062.levPR (Lp NE)) (ps_mem n)
        ⟨(pp_pos NE B).le, pp_le_one NE B⟩) =
      (mach (n := n) (NE := NE) (B := B) (Lt := Lp NE + 1) (K := Kp NE B) (R := Rp NE B)
        ((Lp NE + 2) * Sp n NE B) 1 η (Pool.P0062.levPR (Lp NE)) ⟨hps0.le, (ps_mem n).2⟩
        ⟨(pp_pos NE B).le, (pp_lt_one NE B).le⟩) := rfl
  rw [hmach]
  push_cast at h h1 h2 ⊢
  nlinarith

/-- **Memory of the machine of `regret_concrete`** (P0084's `memBits_mach_le` at the concrete parameters;
the machine reads the day index, and that clock is **not** counted). -/
theorem memBits_concrete {n : ℕ} [NeZero n] (NE B : ℕ) {η : ℝ} :
    (mach (n := n) (NE := NE) (B := B) (Lt := Lp NE + 1) (K := Kp NE B) (R := Rp NE B)
        ((Lp NE + 2) * Sp n NE B) 1 η (Pool.P0062.levPR (Lp NE)) (ps_mem n)
        ⟨(pp_pos NE B).le, pp_le_one NE B⟩).toQ.memBits ≤
      ((Lp NE + 2) * Sp n NE B : ℕ) * Real.logb 2 (NE * n * 2 ^ (Lp NE + 1 + 1) * (B + 1) + 1) +
        (((Lp NE + 2) * Sp n NE B : ℕ) * ((Lp NE + 2) * Sp n NE B : ℕ)) * Real.logb 2 (NE * B + 1) :=
  Pool.P0084.memBits_mach_le _ _ _ _ _ _

end Final

end Pool.P0087
