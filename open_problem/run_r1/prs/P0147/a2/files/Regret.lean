import Pool.P0128.Corr
import Pool.P0126.FOExp
import Pool.P0116.Regret
import Pool.P0134.Estimate

/-!
# Regret of P0128's one-free-observation machine (general parameters)

* **Bridge** (pathwise): on the machine's coin path `zwE ω` built from finitely many day coins, P0128's `FR` is
  P0134's array-driven FO process `FA` (`FR_eq_FA`, via P0116's `ωsT_zzE`/`φT_zzE`); on paths whose start pools fit
  (`fit_of_not_bad`, from `¬ BadF`), the machine's day-`a+1` loss is P0134's `Areal` at unit `a` (`dayLoss_FA`,
  from P0128's `ident` and P0113's `run_inv` through `runW_fst`, P0128's `dayLoss_real`, and P0134's
  `pprobM_congr`). `path_le_FO`: the total loss over days `0, …, NE` is at most
  `1 + Σ_{a<NE} Areal a + NE·1[BadF]` (day `0` costs at most `1`).
* **Law**: P0064's expected loss over the machine's coins is the average over P0082's coin array (P0116's
  `W_eq_bw`, `sum_bw_comp`) and i.i.d. uniform slots (`sum_slots`, `sum_fom_split`), `sum_expLoss_le_FO`.
* **`regret_fom`**: P0134's `E_sum_Areal_le` (unbiasedness up to overflow) and `hA_Aest` (learner hypothesis), then
  P0126's `expected_regret_FO` with `θ_FO = Ns·θ`, `α = Ns·α₀`, `β = Ns·η/2`, `Bep = Ns`, and P0134's
  `Ov_le_notGood`/`bad_le_notGood` with P0126's `prob_notGoodA_le` for the overflow terms.
-/

namespace Pool.P0147.MR

open Finset Pool.P0104 Pool.P0113 Pool.P0128 Pool.P0095 Pool.P0065 Pool.P0082 Pool.P0105 Pool.P0134

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (p : Prm n ι) (NE : ℕ)

section Bridge

variable (ℓ : Pool.P0001.LossSeq n) [NeZero p.Ns] [NeZero n]

/-- The wrapper's coin path from finitely many day coins (then all-`false` coins and slot `0`). -/
def zwE (ω : Fin (NE + 1) → Zw p) : ℕ → Zw p := Pool.P0084.ext ((fun _ => false), ⟨0, NeZero.pos p.Ns⟩) ω

/-- The K-query day coins. -/
def ω1 (ω : Fin (NE + 1) → Zw p) : Fin (NE + 1) → Jd (pv p) → Bool := fun t => (ω t).1

/-- The slots of units `0, …, NE − 1`. -/
def yyOf (ω : Fin (NE + 1) → Zw p) : Fin NE → Fin p.Ns := fun a => (ω a.castSucc).2

theorem zzOf_zwE (ω : Fin (NE + 1) → Zw p) : zzOf p (zwE p NE ω) = Pool.P0116.zzE (pv p) NE (ω1 p NE ω) := by
  funext u x
  unfold zzOf zwE Pool.P0116.zzE Pool.P0084.ext ω1
  split_ifs <;> rfl

/-- **The machine-coin FO process is the array-driven FO process** (P0116's `ωsT_zzE`, `φT_zzE`; the slots of
units `< NE`). -/
theorem FR_eq_FA (hEN : ∀ c, (pv p).E c < NE) (ω : Fin (NE + 1) → Zw p) (a : ℕ) (ha : a ≤ NE) :
    FR p ℓ (zwE p NE ω) a = FA p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) a := by
  unfold FR FA
  rw [zzOf_zwE, Pool.P0116.ωsT_zzE hEN, Pool.P0116.φT_zzE]
  refine foRun_congr_y _ _ _ _ _ _ _ _ _ _ _ _ _ _ a (fun v hv => ?_)
  have hv' : v < NE := by omega
  unfold yF zwE Pool.P0084.ext extY yyOf
  rw [dif_pos (by omega : v < NE + 1), dif_pos hv']
  rfl

end Bridge

section Ident2

variable [NeZero n] [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
  (ℓ : Pool.P0001.LossSeq n) (zw : ℕ → Zw p)

/-- The ideal virtual start pools are the FO process's start pools. -/
theorem SP_eq_FR (h : Hyp (pv p) NE) (a : ℕ) (ha : a ≤ NE) (hfit : ∀ a' < a, Fit p hps hq ℓ zw a') :
    SP (pv p) (ℓv p hps hq ℓ zw) (zzOf p zw) a = startPools (pv p).E (pv p).thr0 (pv p).D (pv p).Lv (pv p).Bt
      (ωsT (pv p) (zzOf p zw)) a (FR p ℓ zw a).pools := by
  unfold SP
  rw [(ident p hps hq ℓ zw h a ha hfit).1]

/-- The virtual loss of copy `c` in unit `a` is its real loss if it is the observed copy, `0` otherwise. -/
theorem lvU_eq (h : Hyp (pv p) NE) (a : ℕ) (ha : a < NE) (hfit : ∀ a' ≤ a, Fit p hps hq ℓ zw a') (c : ι) :
    (lvU (pv p) (ℓv p hps hq ℓ zw) a c : ℝ) =
      if obsAt (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns
        (LF p ℓ) (occSort p.Ns) (ωsT (pv p) (zzOf p zw)) (φT (pv p) (zzOf p zw)) (yF p zw) a = some c
      then LF p ℓ a c else 0 := by
  have hs : (0 : ℝ) < p.Ns := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p.Ns))
  obtain ⟨-, hE⟩ := ident p hps hq ℓ zw h (a + 1) (by omega) (fun a' ha' => hfit a' (by omega))
  have h1 := hE c (a + 1) le_rfl
  have h0 := hE c a (by omega)
  have hC := Chat_succ (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt
    (pv p).lev p.Ns (LF p ℓ) (occSort p.Ns) (ωsT (pv p) (zzOf p zw)) (φT (pv p) (zzOf p zw)) (yF p zw) c a
  have e1 : Chat (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev
      p.Ns (LF p ℓ) (occSort p.Ns) (ωsT (pv p) (zzOf p zw)) (φT (pv p) (zzOf p zw)) (yF p zw) c (a + 1) =
      p.Ns * Pool.P0061.cumL (cuT (pv p) (ℓv p hps hq ℓ zw)) c (a + 1) := h1
  have e0 : Chat (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev
      p.Ns (LF p ℓ) (occSort p.Ns) (ωsT (pv p) (zzOf p zw)) (φT (pv p) (zzOf p zw)) (yF p zw) c a =
      p.Ns * Pool.P0061.cumL (cuT (pv p) (ℓv p hps hq ℓ zw)) c a := by
    rw [← h0]
    exact (est_eq_Chat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a + 1) c a (by omega)).symm
  rw [e1, e0] at hC
  have hcum : Pool.P0061.cumL (cuT (pv p) (ℓv p hps hq ℓ zw)) c (a + 1) =
      Pool.P0061.cumL (cuT (pv p) (ℓv p hps hq ℓ zw)) c a + cuT (pv p) (ℓv p hps hq ℓ zw) a c := by
    simp only [Pool.P0061.cumL, Finset.sum_range_succ]
  rw [hcum] at hC
  rw [mul_add] at hC
  have := add_left_cancel hC
  unfold cuT at this
  split_ifs at this ⊢
  · exact mul_left_cancel₀ hs.ne' this
  · exact (mul_eq_zero.mp this).resolve_left hs.ne'

end Ident2

section PathFacts

variable [NeZero n] [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
  (ℓ : Pool.P0001.LossSeq n) (ω : Fin (NE + 1) → Zw p)

theorem ωsT_zwE (hEN : ∀ c, (pv p).E c < NE) :
    ωsT (pv p) (zzOf p (zwE p NE ω)) = ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K
      (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) := by
  rw [zzOf_zwE, Pool.P0116.ωsT_zzE hEN]

theorem presentT_iff (h : Hyp (pv p) NE) (hEN : ∀ c, (pv p).E c < NE) (a : ℕ) (ha : a ≤ NE)
    (hfit : ∀ a' < a, Fit p hps hq ℓ (zwE p NE ω) a') (c : ι) :
    presentT (pv p) (ℓv p hps hq ℓ (zwE p NE ω)) (zzOf p (zwE p NE ω)) a c ↔
      presF p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) a c := by
  unfold presentT presF
  rw [SP_eq_FR p NE hps hq ℓ (zwE p NE ω) h a ha hfit, ωsT_zwE p NE ω hEN, FR_eq_FA p NE ℓ hEN ω a ha]

theorem obs_eq (hEN : ∀ c, (pv p).E c < NE) (a : ℕ) (ha : a < NE) :
    obsAt (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns
      (LF p ℓ) (occSort p.Ns) (ωsT (pv p) (zzOf p (zwE p NE ω))) (φT (pv p) (zzOf p (zwE p NE ω)))
      (yF p (zwE p NE ω)) a = obsF p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) a := by
  have hFA := FR_eq_FA p NE ℓ hEN ω a ha.le
  unfold FR FA at hFA
  unfold obsAt obsF
  rw [ωsT_zwE p NE ω hEN, zzOf_zwE, Pool.P0116.φT_zzE] at *
  rw [hFA]
  congr 1
  unfold yF zwE Pool.P0084.ext extY yyOf
  rw [dif_pos (by omega : a < NE + 1), dif_pos ha]
  rfl

theorem lvU_eq_bF (h : Hyp (pv p) NE) (hEN : ∀ c, (pv p).E c < NE) (a : ℕ) (ha : a < NE)
    (hfit : ∀ a' ≤ a, Fit p hps hq ℓ (zwE p NE ω) a') (c : ι) :
    lvU (pv p) (ℓv p hps hq ℓ (zwE p NE ω)) a c =
      bF p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) a c := by
  have h1 := lvU_eq p NE hps hq ℓ (zwE p NE ω) h a ha hfit c
  rw [obs_eq p NE ℓ ω hEN a ha] at h1
  have h2 : ((bF p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) a c : ℕ) : ℝ) =
      if obsF p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) a = some c then LF p ℓ a c else 0 := by
    unfold bF LF; split_ifs <;> simp
  exact_mod_cast h1.trans h2.symm

/-- **On a good array, every ideal start pool fits** (`Fit` at every unit before `NE`). -/
theorem fit_of_not_bad (h : Hyp (pv p) NE) (hEN : ∀ c, (pv p).E c < NE)
    (hb : ¬ BadF p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω)) :
    ∀ a < NE, Fit p hps hq ℓ (zwE p NE ω) a := by
  have hmono : ∀ a, Fit p hps hq ℓ (zwE p NE ω) a → ∀ a' ≤ a, Fit p hps hq ℓ (zwE p NE ω) a' :=
    fun a hf a' ha' a'' ha'' => hf a'' (by omega)
  intro a
  induction a with
  | zero =>
    intro h0 a' ha'
    have ha0 : a' = 0 := by omega
    subst ha0
    rw [SP_eq_FR p NE hps hq ℓ (zwE p NE ω) h 0 (by omega) (fun _ h => absurd h (by omega)),
      ωsT_zwE p NE ω hEN, FR_eq_FA p NE ℓ hEN ω 0 (by omega)]
    by_contra hc; exact hb ⟨0, h0, by omega⟩
  | succ a ih =>
    intro haNE a' ha'
    have hfa := ih (by omega)
    rcases Nat.lt_or_eq_of_le ha' with h1 | h1
    · exact hfa a' (by omega)
    · subst h1
      rw [SP_eq_FR p NE hps hq ℓ (zwE p NE ω) h (a + 1) (by omega)
        (fun a'' ha'' => hmono a hfa a'' (by omega)), ωsT_zwE p NE ω hEN, FR_eq_FA p NE ℓ hEN ω (a + 1) (by omega)]
      by_contra hc; exact hb ⟨a + 1, haNE, by omega⟩

end PathFacts

section Day

variable [NeZero n] [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
  (ℓ : Pool.P0001.LossSeq n) (ω : Fin (NE + 1) → Zw p)

/-- **On a good path, the wrapper's expected real loss on day `a + 1` is `Areal`** of the array-driven FO process. -/
theorem dayLoss_FA (h : Hyp (pv p) NE) (hEN : ∀ c, (pv p).E c < NE) (a : ℕ) (ha : a < NE)
    (hfit : ∀ a' ≤ a, Fit p hps hq ℓ (zwE p NE ω) a') :
    Pool.P0015.E (playL p (runW p hps hq ℓ (zwE p NE ω) (a + 1)).1.1) (fun i => ((ℓ (a + 1) i).toNat : ℝ)) =
      Areal p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) a := by
  set ω' := Pool.P0116.arrOf (pv p) NE (ω1 p NE ω) with hω'
  set yy := yyOf p NE ω with hyy
  have hinv := run_inv (p := pv p) (ℓs := ℓv p hps hq ℓ (zwE p NE ω)) (zz := zzOf p (zwE p NE ω)) hps hq h a ha
    (hfit a le_rfl)
  rw [← runW_fst p hps hq ℓ (zwE p NE ω) (a + 1)] at hinv
  set x := (runW p hps hq ℓ (zwE p NE ω) (a + 1)).1.1 with hx
  have hU : ∀ c, c ∈ Pool.P0078.U x ↔ presF p NE ℓ ω' yy a c := fun c => by
    rw [mem_U_of_inv h hinv, presentT_iff p NE hps hq ℓ ω h hEN a ha.le (fun a' ha' => hfit a' (by omega))]
  unfold Areal
  rw [if_pos ha]
  by_cases hne : ∃ c, presF p NE ℓ ω' yy a c
  · rw [if_pos hne]
    obtain ⟨c0, hc0⟩ := hne
    rw [dayLoss_real p (ℓv p hps hq ℓ (zwE p NE ω)) (zzOf p (zwE p NE ω)) h ha hinv ⟨c0, (hU c0).2 hc0⟩]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hc : Pool.P0089.specLoss (L := (pv p).L) (cuT (pv p) (ℓv p hps hq ℓ (zwE p NE ω))) =
        fun s j => (bT (pv p) (ℓv p hps hq ℓ (zwE p NE ω)) s j : ℝ) := rfl
    rw [hc]
    unfold pF
    have hpp := Pool.P0134.pprobM_congr (fun _ : Pool.P0089.Spec ι (pv p).L => (1 : ℝ)) (pv p).η (pv p).δ
      (aw := awT (pv p) (ℓv p hps hq ℓ (zwE p NE ω)) (zzOf p (zwE p NE ω))) (aw' := awF p NE ℓ ω' yy)
      (b := bT (pv p) (ℓv p hps hq ℓ (zwE p NE ω))) (b' := bTF p NE ℓ ω' yy) a
      (fun s hs => by
        unfold awT awF
        funext j
        unfold Pool.P0089.specAw
        rw [presentT_iff p NE hps hq ℓ ω h hEN s (by omega) (fun a' ha' => hfit a' (by omega))])
      (fun s hs => by
        funext j
        unfold bT bTF
        exact lvU_eq_bF p NE hps hq ℓ ω h hEN s (by omega) (fun a' ha' => hfit a' (by omega)) j.1)
    exact congrFun hpp j
  · rw [if_neg hne]
    have hemp : ¬ (Pool.P0078.U x).Nonempty := by
      rintro ⟨c, hc⟩; exact hne ⟨c, (hU c).1 hc⟩
    unfold playL
    split
    · rename_i hh; exact absurd hh hemp
    · rw [Pool.P0064.E_pure']

end Day

section Path

variable [NeZero n] [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
  (ℓ : Pool.P0001.LossSeq n)

theorem Areal_nonneg (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (a : ℕ) :
    0 ≤ Areal p NE ℓ ω' yy a := by
  unfold Areal
  split_ifs
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (pF_nonneg p NE ℓ ω' yy a j) (LF_nonneg p ℓ a j.1)
  · exact Nat.cast_nonneg _
  · exact le_rfl

open Classical in
/-- **Pathwise**: over days `0, …, NE`, the wrapper's expected losses are at most `1 + Σ_{a<NE} Areal a` on a good
(array, slots), and at most `1 + NE` otherwise. -/
theorem path_le_FO (h : Hyp (pv p) NE) (hEN : ∀ c, (pv p).E c < NE) (ω : Fin (NE + 1) → Zw p) :
    ∑ t ∈ range (NE + 1), Pool.P0015.E (playL p (runW p hps hq ℓ (zwE p NE ω) t).1.1)
        (fun i => ((ℓ t i).toNat : ℝ)) ≤
      1 + ∑ a ∈ range NE, Areal p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) a +
        NE * (if BadF p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) then 1 else 0) := by
  have hle1 : ∀ t (x : Raw p), Pool.P0015.E (playL p x) (fun i => ((ℓ t i).toNat : ℝ)) ≤ 1 :=
    fun t x => Pool.P0084.E_le_one _ _ fun i => by cases ℓ t i <;> simp
  rw [Finset.sum_range_succ']
  have h0 := hle1 0 (runW p hps hq ℓ (zwE p NE ω) 0).1.1
  have hA0 : 0 ≤ ∑ a ∈ range NE, Areal p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) a :=
    Finset.sum_nonneg fun a _ => Areal_nonneg p NE ℓ _ _ a
  by_cases hb : BadF p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω)
  · rw [if_pos hb, mul_one]
    have : ∑ a ∈ range NE, Pool.P0015.E (playL p (runW p hps hq ℓ (zwE p NE ω) (a + 1)).1.1)
        (fun i => ((ℓ (a + 1) i).toNat : ℝ)) ≤ ∑ _a ∈ range NE, (1 : ℝ) :=
      Finset.sum_le_sum fun a _ => hle1 _ _
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    linarith
  · rw [if_neg hb, mul_zero, add_zero]
    have hfit := fit_of_not_bad p NE hps hq ℓ ω h hEN hb
    have hday : ∀ a ∈ range NE, Pool.P0015.E (playL p (runW p hps hq ℓ (zwE p NE ω) (a + 1)).1.1)
        (fun i => ((ℓ (a + 1) i).toNat : ℝ)) = Areal p NE ℓ (Pool.P0116.arrOf (pv p) NE (ω1 p NE ω)) (yyOf p NE ω) a :=
      fun a ha => dayLoss_FA p NE hps hq ℓ ω h hEN a (Finset.mem_range.1 ha)
        (fun a' ha' => hfit a' (by have := Finset.mem_range.1 ha; omega))
    rw [Finset.sum_congr rfl hday]
    linarith

end Path

section Law

open Pool.P0046
open scoped Pool.P0064

attribute [local instance] Pool.P0082.coinFintype Pool.P0116.dayFintype

variable [NeZero n] [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
  (ℓ : Pool.P0001.LossSeq n)

theorem zwE_lt (ω : Fin (NE + 1) → Zw p) {i : ℕ} (hi : i < NE + 1) : zwE p NE ω i = ω ⟨i, hi⟩ := by
  simp [zwE, Pool.P0084.ext, hi]

/-- The wrapper's coin weight factorises: the K-query day coins times uniform slots. -/
theorem W_fom (ω : Fin (NE + 1) → (fom p hps hq).Z) :
    (fom p hps hq).W ω = (∏ t, Pool.P0051.bernWt (qd (pv p) ps q) (ω t).1) * ∏ _t : Fin (NE + 1), (1 / (p.Ns : ℝ)) := by
  unfold Pool.P0064.QCoinAlg.W
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have := fomν_apply p hps hq (ω t)
  rw [div_eq_mul_one_div] at this
  exact this

/-- One day's expected loss as a sum over the coins of days `0, …, NE`. -/
theorem expLoss_eq_FO (t : ℕ) (ht : t ≤ NE + 1) :
    (fom p hps hq).toQ.expLoss ℓ t =
      ∑ ω : Fin (NE + 1) → (fom p hps hq).Z, (fom p hps hq).W ω *
        Pool.P0015.E (playL p (runW p hps hq ℓ (zwE p NE ω) t).1.1) (fun i => ((ℓ t i).toNat : ℝ)) := by
  rw [Pool.P0064.expLoss_eq, ← Pool.P0084.sum_W_restrict (fom p hps hq) t _ (NE + 1) ht]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hfun : (fun i : Fin t => ω (Fin.castLE ht i)) = fun i : Fin t => zwE p NE ω (i : ℕ) := by
    funext i
    rw [zwE_lt p NE ω (lt_of_lt_of_le i.2 ht)]
    rfl
  have hrun : (fom p hps hq).runFin ℓ t (fun i => ω (Fin.castLE ht i)) = runW p hps hq ℓ (zwE p NE ω) t := by
    rw [hfun, runW_eq_runFin p hps hq ℓ (zwE p NE ω) t]
  rw [hrun]
  rfl


/-- **The day-coin law is P0091's array law** on the array bits (P0116's bridge, for any function of the array). -/
theorem sum_day_arr (H : (SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) → ℝ) :
    ∑ ω1 : Fin (NE + 1) → (mach (pv p) hps hq).Z, (mach (pv p) hps hq).W ω1 * H (Pool.P0116.arrOf (pv p) NE ω1) =
      ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' * H ω' := by
  calc ∑ ω1 : Fin (NE + 1) → (mach (pv p) hps hq).Z, (mach (pv p) hps hq).W ω1 * H (Pool.P0116.arrOf (pv p) NE ω1)
      = ∑ y : Fin (NE + 1) × Jd (pv p) → Bool,
          bw (fun tj : Fin (NE + 1) × Jd (pv p) => qd (pv p) ps q tj.2) y * H (y ∘ Pool.P0116.σT (pv p) NE) := by
        refine Fintype.sum_equiv (Equiv.curry (Fin (NE + 1)) (Jd (pv p)) Bool).symm _ _ ?_
        intro ω
        rw [Pool.P0116.W_eq_bw hps hq ω]
        rfl
    _ = ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool,
          bw (fun x => qd (pv p) ps q (Pool.P0116.σT (pv p) NE x).2) ω' * H ω' :=
        Pool.P0084.sum_bw_comp _ (Pool.P0116.σT (pv p) NE) (Pool.P0116.σT_inj (pv p) NE) H
    _ = _ := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        congr 1
        unfold bw Pool.P0048.wtv Pool.P0048.cw
        refine Finset.prod_congr rfl fun x _ => ?_
        rcases x with ⟨e | ⟨a, r, l, k⟩, c⟩ <;> rfl


/-- Marginalizing the slots of days `0, …, NE` (the last one is unused). -/
theorem sum_slots (F : (Fin NE → Fin p.Ns) → ℝ) :
    ∑ ω2 : Fin (NE + 1) → Fin p.Ns, (∏ _t : Fin (NE + 1), (1 / (p.Ns : ℝ))) * F (fun a => ω2 a.castSucc) =
      ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * F yy := by
  have hs : (0 : ℝ) < p.Ns := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p.Ns))
  rw [Pool.P0070.sum_snoc]
  refine Finset.sum_congr rfl fun yy _ => ?_
  have hinit : ∀ x : Fin p.Ns, (fun a : Fin NE => (Fin.snoc yy x : Fin (NE + 1) → Fin p.Ns) a.castSucc) = yy :=
    fun x => funext fun a => Fin.snoc_castSucc (α := fun _ => Fin p.Ns) (p := yy) (x := x) (i := a)
  simp only [hinit]
  have hw : Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy = ∏ _t : Fin NE, (1 / (p.Ns : ℝ)) := rfl
  rw [hw, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
  field_simp

/-- **The wrapper's coin law is the K-query day-coin law times uniform slots.** -/
theorem sum_fom_split (G : (Fin (NE + 1) → Jd (pv p) → Bool) → (Fin NE → Fin p.Ns) → ℝ) :
    ∑ ω : Fin (NE + 1) → (fom p hps hq).Z, (fom p hps hq).W ω * G (ω1 p NE ω) (yyOf p NE ω) =
      ∑ ω1 : Fin (NE + 1) → (mach (pv p) hps hq).Z, (mach (pv p) hps hq).W ω1 *
        ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * G ω1 yy := by
  have hW1 : ∀ ω1 : Fin (NE + 1) → (mach (pv p) hps hq).Z,
      (mach (pv p) hps hq).W ω1 = ∏ t, Pool.P0051.bernWt (qd (pv p) ps q) (ω1 t) := by
    intro ω1
    unfold Pool.P0064.QCoinAlg.W
    refine Finset.prod_congr rfl fun t _ => ?_
    exact Pool.P0051.bernVec_apply (qd_mem (pv p) hps hq) (ω1 t)
  let e' : (Fin (NE + 1) → (fom p hps hq).Z) ≃
      (Fin (NE + 1) → (mach (pv p) hps hq).Z) × (Fin (NE + 1) → Fin p.Ns) :=
    Equiv.arrowProdEquivProdArrow (Fin (NE + 1)) (fun _ => (mach (pv p) hps hq).Z) (fun _ => Fin p.Ns)
  calc ∑ ω : Fin (NE + 1) → (fom p hps hq).Z, (fom p hps hq).W ω * G (ω1 p NE ω) (yyOf p NE ω)
      = ∑ x : (Fin (NE + 1) → (mach (pv p) hps hq).Z) × (Fin (NE + 1) → Fin p.Ns),
          (mach (pv p) hps hq).W x.1 * ((∏ _t : Fin (NE + 1), (1 / (p.Ns : ℝ))) * G x.1 (fun a => x.2 a.castSucc)) :=
        Fintype.sum_equiv e' _ _ (fun ω => by
          rw [W_fom p NE hps hq, hW1, mul_assoc]
          rfl)
    _ = ∑ ω1 : Fin (NE + 1) → (mach (pv p) hps hq).Z, ∑ ω2 : Fin (NE + 1) → Fin p.Ns,
          (mach (pv p) hps hq).W ω1 * ((∏ _t : Fin (NE + 1), (1 / (p.Ns : ℝ))) * G ω1 (fun a => ω2 a.castSucc)) :=
        Fintype.sum_prod_type _
    _ = _ := by
        refine Finset.sum_congr rfl fun ω1 _ => ?_
        rw [← Finset.mul_sum, sum_slots p NE (fun yy => G ω1 yy)]


open Classical in
/-- **Expected loss of the one-free-observation machine** over days `0, …, NE`: at most
`1 + E_{pC ps q × uniform slots}[Σ_{a<NE} Areal a + NE·[BadF]]`. -/
theorem sum_expLoss_le_FO (h : Hyp (pv p) NE) (hEN : ∀ c, (pv p).E c < NE) :
    ∑ t ∈ range (NE + 1), (fom p hps hq).toQ.expLoss ℓ t ≤
      1 + ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
        ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
          (∑ a ∈ range NE, Areal p NE ℓ ω' yy a + NE * (if BadF p NE ℓ ω' yy then 1 else 0)) := by
  set A := fom p hps hq with hA
  have hW0 : ∀ (T : ℕ) (ω : Fin T → A.Z), 0 ≤ A.W ω := fun _ _ =>
    Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  set Gf : (Fin (NE + 1) → Jd (pv p) → Bool) → (Fin NE → Fin p.Ns) → ℝ := fun ω1 yy =>
    ∑ a ∈ range NE, Areal p NE ℓ (Pool.P0116.arrOf (pv p) NE ω1) yy a +
      NE * (if BadF p NE ℓ (Pool.P0116.arrOf (pv p) NE ω1) yy then 1 else 0) with hGf
  have hday : ∀ t ∈ range (NE + 1), A.toQ.expLoss ℓ t =
      ∑ ω : Fin (NE + 1) → A.Z, A.W ω * Pool.P0015.E (playL p (runW p hps hq ℓ (zwE p NE ω) t).1.1)
        (fun i => ((ℓ t i).toNat : ℝ)) := fun t ht =>
    expLoss_eq_FO p NE hps hq ℓ t (by have := Finset.mem_range.mp ht; omega)
  rw [Finset.sum_congr rfl hday, Finset.sum_comm]
  calc ∑ ω : Fin (NE + 1) → A.Z, ∑ t ∈ range (NE + 1), A.W ω *
        Pool.P0015.E (playL p (runW p hps hq ℓ (zwE p NE ω) t).1.1) (fun i => ((ℓ t i).toNat : ℝ))
      ≤ ∑ ω : Fin (NE + 1) → A.Z, A.W ω * (1 + Gf (ω1 p NE ω) (yyOf p NE ω)) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hW0 _ ω)
        have := path_le_FO p NE hps hq ℓ h hEN ω
        simp only [hGf]
        linarith
    _ = 1 + ∑ ω : Fin (NE + 1) → A.Z, A.W ω * Gf (ω1 p NE ω) (yyOf p NE ω) := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib]
        rw [Pool.P0064.sum_W]
    _ = 1 + ∑ ω1 : Fin (NE + 1) → (mach (pv p) hps hq).Z, (mach (pv p) hps hq).W ω1 *
          ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * Gf ω1 yy := by
        rw [sum_fom_split p NE hps hq Gf]
    _ = _ := by
        rw [sum_day_arr p NE hps hq (fun ω' => ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
          (∑ a ∈ range NE, Areal p NE ℓ ω' yy a + NE * (if BadF p NE ℓ ω' yy then 1 else 0)))]

end Law

section SlotPMF

variable [NeZero p.Ns]

/-- A uniform law on the slots (for P0126's `ν`). -/
noncomputable def fomν_slot : PMF (Fin p.Ns) :=
  PMF.ofFintype (fun _ => ((p.Ns : ENNReal))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [NeZero.ne p.Ns]) (by simp))

theorem fomν_slot_apply : ∀ z, (fomν_slot p z).toReal = 1 / p.Ns := by
  intro z
  unfold fomν_slot
  rw [PMF.ofFintype_apply]
  simp [ENNReal.toReal_inv]

end SlotPMF

section Main

attribute [local instance] Pool.P0082.coinFintype

variable [NeZero n] [NeZero p.Ns] (ℓ : Pool.P0001.LossSeq n)

open Classical in
/-- **Regret of the one-free-observation machine** (general parameters). For every loss sequence, over days
`0, …, NE`, the play-blind one-query machine `fom p` has regret at most `1 + [P0126's bound with
θ_FO = Ns·θ, α = Ns·α₀, β = Ns·η/2, Bep = Ns] + 2·NE·P_bad`, where `α₀ = (2L+1)(log |Spec| + δ·NE)/η` and
`P_bad = NE·D·δs + NE·D·(Lf+1)·K·delta`. -/
theorem regret_fom [Nonempty ι] (h : Hyp (pv p) NE) (hEN : ∀ c, (pv p).E c < NE) (hB : BtHyp (pv p).D (pv p).Bt)
    {Lsch : ℕ} (hlevT : (pv p).lev = Pool.P0085.levTh Lsch (pv p).Bt) (hLv2 : Lsch + 2 ≤ (pv p).Lv)
    (hLt : Lsch ≤ (pv p).Lf) (hT : (pv p).Bt 0 ∣ NE) (cstar : Fin n → ℕ → ℕ → ι)
    (hE : ∀ i j a, j ≤ (pv p).D - 1 → (pv p).Bt j ∣ a → a < NE → (pv p).E (cstar i j a) = a)
    (hthr : ∀ i j a, j ≤ (pv p).D - 1 → (pv p).Bt j ∣ a → a < NE → (pv p).thr0 (cstar i j a) = j)
    (harm : ∀ i j a, j ≤ (pv p).D - 1 → (pv p).Bt j ∣ a → a < NE → p.arm (cstar i j a) = i)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ∀ j, j + 1 < (pv p).D → ((pv p).Bt j : ℝ) ≤ ρ * (pv p).Bt (j + 1))
    {ps q : ℝ} (hps0 : 0 < ps) (hps1 : ps ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hEm : Monotone (pv p).E) (hθ : 0 ≤ (pv p).θ) (hR1 : 1 ≤ (pv p).R) (hη : 0 < (pv p).η)
    (hTm : (NE : ℝ) ≤ 2 ^ ((pv p).R - 1) * (pv p).θ) (M0 : ℝ) (kk : ℕ) (hM0 : 16 * (pv p).R ≤ M0)
    (hk : 4 * (pv p).R * kk ≤ M0) (hq : q * (Real.exp 1 - 1) ≤ 1 / (32 * (pv p).R)) (s0 : ℕ) (δs : ℝ)
    (hs : ∀ a r : ℕ, a < NE → r < (pv p).D →
      ∑ F ∈ (Finset.univ.filter fun c => (pv p).E c = a ∧ (pv p).thr0 c = r).powerset,
        ps ^ F.card * (1 - ps) ^ ((Finset.univ.filter fun c => (pv p).E c = a ∧ (pv p).thr0 c = r).card - F.card) *
          (if s0 < F.card then 1 else 0) ≤ δs)
    (S' : ℕ) (hM0S : M0 ≤ S') (hρS : (1 - 1 / (4 * (pv p).R : ℝ)) ^ (pv p).K *
      ((S' : ℝ) + (s0 + (pv p).D * (pv p).Lv * S')) ≤ S')
    (hsl : ((pv p).D : ℝ) * ((s0 + (pv p).D * (pv p).Lv * S') + ((pv p).Lv - 1 : ℕ) * S') +
      (pv p).D * s0 + 1 ≤ p.Ns) {x : ℝ} (hx : 0 < x) :
    (fom p ⟨hps0.le, hps1⟩ ⟨hq0, hq1.le⟩).toQ.regret ℓ (NE + 1) ≤
      1 + (((p.Ns * (pv p).θ + (pv p).R * (p.Ns * ((2 * (pv p).L + 1) *
          (Real.log (Fintype.card (Pool.P0089.Spec ι (pv p).L)) + 2 * ((pv p).δ / 2) * NE) / (pv p).η)) +
            2 * p.Ns * x) * (NE / (pv p).Bt 0) + p.Ns * ((pv p).η / 2) * NE +
          2 * Real.sqrt (p.Ns * x) * (NE / Real.sqrt ((pv p).Bt 0))) +
        ((p.Ns * (pv p).θ + (pv p).R * (p.Ns * ((2 * (pv p).L + 1) *
          (Real.log (Fintype.card (Pool.P0089.Spec ι (pv p).L)) + 2 * ((pv p).δ / 2) * NE) / (pv p).η)) +
            2 * p.Ns * x) * ρ + 2 * Real.sqrt (p.Ns * x) * ρ * Real.sqrt ((pv p).Bt 0) + p.Ns) *
          (((pv p).D * (pv p).Lv * (s0 + (pv p).D * (pv p).Lv * S' + 1) : ℝ) /
              (ps * (1 - q) ^ ((pv p).K * ((pv p).D * (2 * Lsch + NE / 2 ^ Lsch + 1)))) +
            (pv p).D * NE * (NE * (pv p).D * δs + NE * (pv p).D * ((pv p).Lf + 1) * (pv p).K *
              Pool.P0042.delta (Fintype.card ι) q (pv p).R kk M0)) +
        NE * p.Ns * ((NE * (pv p).D * δs + NE * (pv p).D * ((pv p).Lf + 1) * (pv p).K *
              Pool.P0042.delta (Fintype.card ι) q (pv p).R kk M0) + (pv p).D * NE * (NE + 1) * Real.exp (-x))) +
      2 * NE * (NE * (pv p).D * δs + NE * (pv p).D * ((pv p).Lf + 1) * (pv p).K *
        Pool.P0042.delta (Fintype.card ι) q (pv p).R kk M0) := by
  classical
  set Pb := (NE * (pv p).D * δs + NE * (pv p).D * ((pv p).Lf + 1) * (pv p).K *
    Pool.P0042.delta (Fintype.card ι) q (pv p).R kk M0 : ℝ) with hPb
  have hps : 0 ≤ ps ∧ ps ≤ 1 := ⟨hps0.le, hps1⟩
  have hqq : 0 ≤ q ∧ q ≤ 1 := ⟨hq0, hq1.le⟩
  have hNs1 : (1 : ℝ) ≤ p.Ns := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p.Ns)
  -- the comparator
  obtain ⟨istar, hbest⟩ := Pool.P0001.exists_bestLoss_eq ℓ (NE + 1)
  set g : ℕ → ℝ := fun u => ((ℓ (u + 1) istar).toNat : ℝ) with hgdef
  have hbest' : ∑ u ∈ range NE, g u ≤ Pool.P0001.bestLoss ℓ (NE + 1) := by
    rw [hbest, Pool.P0001.cumLoss, Finset.sum_range_succ']
    have : (0 : ℝ) ≤ ((ℓ 0 istar).toNat : ℝ) := Nat.cast_nonneg _
    simp only [hgdef]
    linarith
  -- the machine's expected loss
  have hexp := sum_expLoss_le_FO p NE hps hqq ℓ h hEN
  -- weights
  have hw0 : ∀ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, 0 ≤ Pool.P0048.wtv (Pool.P0091.pC ps q) ω' := by
    intro ω'
    refine Pool.P0048.wtv_nonneg (fun x => ?_) (fun x => ?_) ω' <;>
      rcases x with ⟨s | s, c⟩ <;> simp [Pool.P0091.pC, Pool.P0073.qOfT] <;> linarith
  have hsw : ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' = 1 :=
    Pool.P0048.sum_wtv _
  have hwR0 : ∀ yy : Fin NE → Fin p.Ns, 0 ≤ Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy := Pool.P0119.wR_nonneg_s p.Ns
  have hsR : ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy = 1 := Pool.P0126.sum_wR_one NE
  -- the schedule
  have hlev' : ∀ r a, (pv p).lev r a + 1 < (pv p).Lv := h.hlev
  have hlevLt : ∀ a < NE, ∀ r < (pv p).D, (pv p).lev r a ≤ (pv p).Lf := fun a _ r _ => by
    rw [hlevT]; have := Pool.P0062.levPR_le Lsch ((a + 1) / (pv p).Bt r - 1)
    unfold Pool.P0085.levTh; omega
  have hTθ : (p.Ns : ℝ) * NE ≤ 2 ^ ((pv p).R - 1) * (p.Ns * (pv p).θ) := by
    have : (0 : ℝ) ≤ p.Ns := Nat.cast_nonneg _
    nlinarith
  -- the not-good probability
  set NG : (SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) → (Fin NE → Fin p.Ns) → ℝ := fun ω' yy =>
    if Pool.P0119.GoodA (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt
      (pv p).lev p.Ns (LF p ℓ) NE (s0 + (pv p).D * (pv p).Lv * S' + 1)
      (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (φC NE (pv p).D (pv p).Lf (pv p).K ω') (extY p.Ns yy)
    then 0 else 1 with hNG
  have hNG0 : ∀ ω' yy, 0 ≤ NG ω' yy := fun ω' yy => by simp only [hNG]; split_ifs <;> norm_num
  have hPna : ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
      ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * NG ω' yy ≤ Pb := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ yy : Fin NE → Fin p.Ns, ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool,
          Pool.P0048.wtv (Pool.P0091.pC ps q) ω' * (Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * NG ω' yy)
        = ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
            ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' * NG ω' yy := by
          refine Finset.sum_congr rfl fun yy _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω' _ => by ring
      _ ≤ ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * Pb := by
          refine Finset.sum_le_sum fun yy _ => mul_le_mul_of_nonneg_left ?_ (hwR0 yy)
          convert Pool.P0126.prob_notGoodA_le (E := (pv p).E) (thr0 := (pv p).thr0) (θ := p.Ns * (pv p).θ)
            (R := (pv p).R) (K := (pv p).K) (D := (pv p).D) (Lv := (pv p).Lv) (Bt := (pv p).Bt) (lev := (pv p).lev)
            (NE := NE) (Lt := (pv p).Lf) (s := p.Ns) (L := LF p ℓ) hps hq0 hq1.le hEm hB h.hLv hlev'
            (LF_nonneg p ℓ) (LF_le_one p ℓ) hR1 hTθ M0 kk hM0 hk hq hlevLt s0 δs hs S' hM0S hρS hsl (extY p.Ns yy)
      _ = Pb := by rw [← Finset.sum_mul, hsR, one_mul]
  -- the real loss is at most the estimated loss plus overflow
  have hAr : ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
      ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
        (∑ a ∈ range NE, Areal p NE ℓ ω' yy a + NE * (if BadF p NE ℓ ω' yy then 1 else 0)) ≤
      ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
        ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
          (∑ a ∈ range NE, Aest p NE ℓ ω' yy a + 2 * NE * NG ω' yy) := by
    refine Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left ?_ (hw0 ω')
    have h1 := E_sum_Areal_le p NE ℓ h.hD h.hLv hlev' ω'
    have h2 : ∀ yy : Fin NE → Fin p.Ns, ∑ a ∈ range NE, (Aest p NE ℓ ω' yy a + Ov p NE ℓ ω' yy a) +
        NE * (if BadF p NE ℓ ω' yy then 1 else 0) ≤ ∑ a ∈ range NE, Aest p NE ℓ ω' yy a + 2 * NE * NG ω' yy := by
      intro yy
      rw [Finset.sum_add_distrib]
      have h3 : ∑ a ∈ range NE, Ov p NE ℓ ω' yy a ≤ NE * NG ω' yy := by
        calc ∑ a ∈ range NE, Ov p NE ℓ ω' yy a ≤ ∑ _a ∈ range NE, NG ω' yy :=
              Finset.sum_le_sum fun a ha => Ov_le_notGood p NE ℓ ω' yy _ a (Finset.mem_range.1 ha)
          _ = NE * NG ω' yy := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h4 := bad_le_notGood p NE ℓ h.hD h.hLv ω' yy (s0 + (pv p).D * (pv p).Lv * S' + 1)
      have hNE : (0 : ℝ) ≤ NE := Nat.cast_nonneg _
      have h5 : (NE : ℝ) * (if BadF p NE ℓ ω' yy then 1 else 0) ≤ NE * NG ω' yy :=
        mul_le_mul_of_nonneg_left h4 hNE
      linarith
    calc ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
          (∑ a ∈ range NE, Areal p NE ℓ ω' yy a + NE * (if BadF p NE ℓ ω' yy then 1 else 0))
        = ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * ∑ a ∈ range NE, Areal p NE ℓ ω' yy a +
          ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
            (NE * (if BadF p NE ℓ ω' yy then 1 else 0)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun yy _ => by ring
      _ ≤ ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
            ∑ a ∈ range NE, (Aest p NE ℓ ω' yy a + Ov p NE ℓ ω' yy a) +
          ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
            (NE * (if BadF p NE ℓ ω' yy then 1 else 0)) := by linarith
      _ = ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
            (∑ a ∈ range NE, (Aest p NE ℓ ω' yy a + Ov p NE ℓ ω' yy a) +
              NE * (if BadF p NE ℓ ω' yy then 1 else 0)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun yy _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun yy _ => mul_le_mul_of_nonneg_left (h2 yy) (hwR0 yy)
  -- P0126 on the estimated loss
  have hP := Pool.P0126.expected_regret_FO (E := (pv p).E) (thr0 := (pv p).thr0) (θ := p.Ns * (pv p).θ)
    (R := (pv p).R) (K := (pv p).K) (D := (pv p).D) (Lv := (pv p).Lv) (Bt := (pv p).Bt) (NE := NE)
    (Lt := (pv p).Lf) (s := p.Ns) (L := LF p ℓ) (Ld := Lsch) hB hLv2 hLt hT (cstar istar)
    (fun j a hj hd ha => hE istar j a hj hd ha) (fun j a hj hd ha => hthr istar j a hj hd ha)
    (LF_nonneg p ℓ) (LF_le_one p ℓ) g
    (fun j a u hj hd ha => by simp only [LF, harm istar j a hj hd ha, hgdef])
    (Aest p NE ℓ) (p.Ns * ((2 * (pv p).L + 1) *
      (Real.log (Fintype.card (Pool.P0089.Spec ι (pv p).L)) + 2 * ((pv p).δ / 2) * NE) / (pv p).η))
    (p.Ns * ((pv p).η / 2)) p.Ns
    (by have : (1 : ℝ) ≤ Fintype.card (Pool.P0089.Spec ι (pv p).L) := by exact_mod_cast Fintype.card_pos
        have := Real.log_nonneg this; have := h.hδ; positivity)
    (by positivity) (by positivity) hR1 (by positivity)
    (fun ω' yy f a b hab hpres => by
      have := hA_Aest p NE ℓ h hη ω' yy f a b hab (fun u h1 h2 => by
        obtain ⟨r, l, hm⟩ := hpres u h1 h2
        refine ⟨r, l, ?_⟩
        unfold FA; rw [hlevT]; exact hm)
      unfold FA at this
      rw [hlevT] at this
      linarith)
    (fun ω' yy u => by
      have h1 := Aest_le p NE ℓ ω' yy u
      have h2 : 0 ≤ g u := Nat.cast_nonneg _
      linarith)
    ρ hρ0 hρ hps0 hps1 hq0 hq1 hEm hTθ M0 kk hM0 hk hq s0 δs hs S' hM0S hρS hsl
    (fomν_slot p) (fomν_slot_apply p) hx
  have hP' : ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
      ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
        ∑ u ∈ range NE, (Aest p NE ℓ ω' yy u - g u) ≤
      (((p.Ns * (pv p).θ + (pv p).R * (p.Ns * ((2 * (pv p).L + 1) *
            (Real.log (Fintype.card (Pool.P0089.Spec ι (pv p).L)) + 2 * ((pv p).δ / 2) * NE) / (pv p).η)) +
              2 * p.Ns * x) * (NE / (pv p).Bt 0) + p.Ns * ((pv p).η / 2) * NE +
            2 * Real.sqrt (p.Ns * x) * (NE / Real.sqrt ((pv p).Bt 0))) +
          ((p.Ns * (pv p).θ + (pv p).R * (p.Ns * ((2 * (pv p).L + 1) *
            (Real.log (Fintype.card (Pool.P0089.Spec ι (pv p).L)) + 2 * ((pv p).δ / 2) * NE) / (pv p).η)) +
              2 * p.Ns * x) * ρ + 2 * Real.sqrt (p.Ns * x) * ρ * Real.sqrt ((pv p).Bt 0) + p.Ns) *
            (((pv p).D * (pv p).Lv * (s0 + (pv p).D * (pv p).Lv * S' + 1) : ℝ) /
                (ps * (1 - q) ^ ((pv p).K * ((pv p).D * (2 * Lsch + NE / 2 ^ Lsch + 1)))) +
              (pv p).D * NE * (NE * (pv p).D * δs + NE * (pv p).D * ((pv p).Lf + 1) * (pv p).K *
                Pool.P0042.delta (Fintype.card ι) q (pv p).R kk M0)) +
          NE * p.Ns * ((NE * (pv p).D * δs + NE * (pv p).D * ((pv p).Lf + 1) * (pv p).K *
                Pool.P0042.delta (Fintype.card ι) q (pv p).R kk M0) + (pv p).D * NE * (NE + 1) * Real.exp (-x))) := by
    convert hP using 2
    ext; simp
  -- split the expectation
  have hsplit : ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
      ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
        (∑ a ∈ range NE, Aest p NE ℓ ω' yy a + 2 * NE * NG ω' yy) =
      ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
        ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
          ∑ u ∈ range NE, (Aest p NE ℓ ω' yy u - g u) + ∑ u ∈ range NE, g u +
      2 * NE * ∑ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
        ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * NG ω' yy := by
    have e1 : ∀ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool,
        ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
          (∑ a ∈ range NE, Aest p NE ℓ ω' yy a + 2 * NE * NG ω' yy) =
        ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
          ∑ u ∈ range NE, (Aest p NE ℓ ω' yy u - g u) + ∑ u ∈ range NE, g u +
        2 * NE * ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * NG ω' yy := by
      intro ω'
      have e2 : ∀ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
          (∑ a ∈ range NE, Aest p NE ℓ ω' yy a + 2 * NE * NG ω' yy) =
          Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * ∑ u ∈ range NE, (Aest p NE ℓ ω' yy u - g u) +
          Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * ∑ u ∈ range NE, g u +
          2 * NE * (Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * NG ω' yy) := by
        intro yy; rw [Finset.sum_sub_distrib]; ring
      rw [Finset.sum_congr rfl fun yy _ => e2 yy, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hsR, one_mul, ← Finset.mul_sum]
    have e3 : ∀ ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
        ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
          (∑ a ∈ range NE, Aest p NE ℓ ω' yy a + 2 * NE * NG ω' yy) =
        Pool.P0048.wtv (Pool.P0091.pC ps q) ω' * ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
          ∑ u ∈ range NE, (Aest p NE ℓ ω' yy u - g u) +
        Pool.P0048.wtv (Pool.P0091.pC ps q) ω' * ∑ u ∈ range NE, g u +
        2 * NE * (Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
          ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * NG ω' yy) := by
      intro ω'; rw [e1]; ring
    rw [Finset.sum_congr rfl fun ω' _ => e3 ω', Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hsw, one_mul, ← Finset.mul_sum]
  unfold Pool.P0015.QMachine.regret
  have hNE0 : (0 : ℝ) ≤ NE := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hPna (by positivity : (0 : ℝ) ≤ 2 * NE)
  linarith

end Main

end Pool.P0147.MR
