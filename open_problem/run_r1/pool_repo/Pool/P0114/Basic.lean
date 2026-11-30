import Pool.P0055.Subsample
import Pool.P0023.Concentration
import Pool.P0018.Pexp

/-!
# Tools for high-probability bounds on subsampled play

* `withLoss M R`: `M` with a ghost counter of its realized loss (P0023's `augment` + `counterNext`).
* `WhpRegret M R H i B δ`: on every loss sequence and every horizon `m ≤ H`, the realized loss of `M` minus the loss
  of arm `i` is `≥ B` with probability `≤ δ`.
* `stateDist_map_lump`: a lumping lemma (a map of states that commutes with the kernels pushes the state law forward),
  and `probGe_lump`.
* `probP`, `probP_le_add`: probabilities of events under the state law, and the union bound.
* `SubC`: subsampled play of `A` with a ghost driven by the round and the coin only, and its mixture identity
  `stateDist_SubC_toReal` (the analogue of P0055's `stateDist_Sub_toReal`).
-/

open Pool.P0001 Pool.P0012 Pool.P0023 Pool.P0055 Finset
open scoped ENNReal

namespace Pool.P0114

variable {n : ℕ}

/-! ### Realized-loss counter and the whp-regret predicate -/

/-- Saturating increment of a counter in `Fin (R+1)` when `b` holds (the value of P0023's `counterNext`). -/
def bump (R : ℕ) (g : Fin (R + 1)) (b : Bool) : Fin (R + 1) :=
  if b then ⟨min (g.val + 1) R, by omega⟩ else g

/-- `M` with a saturating ghost counter (in `Fin (R+1)`) of its realized loss. It is P0023's `augment` with
`counterNext` (`withLoss_eq_augment`), written out so that its state type unfolds reducibly. -/
@[reducible] noncomputable def withLoss (M : Machine n) (R : ℕ) : Machine n where
  State := M.State × Fin (R + 1)
  init := M.init.map fun s => (s, 0)
  act t p := M.act t p.1
  next t p a b := (M.next t p.1 a b).map fun s' => (s', bump R p.2 b)

lemma withLoss_eq_augment (M : Machine n) (R : ℕ) :
    withLoss M R = augment M (Fin (R + 1)) 0 (counterNext M R (fun _ _ _ b _ => b)) := rfl

lemma withLoss_isHomogeneous (M : Machine n) (R : ℕ) (hM : M.IsHomogeneous) :
    (withLoss M R).IsHomogeneous := by
  refine ⟨fun t p => hM.1 t p.1, fun t p a b => ?_⟩
  change (M.next t p.1 a b).map _ = (M.next 0 p.1 a b).map _
  rw [hM.2 t p.1 a b]

lemma cumLoss_succ' (ℓ : LossSeq n) (i : Fin n) (t : ℕ) :
    cumLoss ℓ (t + 1) i = cumLoss ℓ t i + ((ℓ t i).toNat : ℝ) := by
  simp [cumLoss, Finset.sum_range_succ]

/-- On reachable states of `withLoss M R` at round `t`, the counter is at most `t`. -/
lemma withLoss_counter_le (M : Machine n) (R : ℕ) (ℓ : LossSeq n) :
    ∀ t (p : (withLoss M R).State), (withLoss M R).stateDist ℓ t p ≠ 0 → (p.2 : ℕ) ≤ t := by
  refine Pool.P0018.stateDist_support_of_invariant _ ℓ (fun t (p : (withLoss M R).State) => (p.2 : ℕ) ≤ t)
    ?_ ?_
  · intro p hp
    change (M.init.map fun s => (s, (0 : Fin (R + 1)))) p ≠ 0 at hp
    rw [← PMF.mem_support_iff, PMF.support_map] at hp
    obtain ⟨s, -, rfl⟩ := hp
    simp
  · intro t p hp a _ p' hp'
    change ((M.next t p.1 a (ℓ t a)).map fun s' => (s', bump R p.2 (ℓ t a))) p' ≠ 0 at hp'
    rw [← PMF.mem_support_iff, PMF.support_map] at hp'
    obtain ⟨s', -, rfl⟩ := hp'
    simp only [bump]
    split_ifs
    · simp only; omega
    · omega

/-- **The counter is the realized loss** (no saturation before round `R`): for `m ≤ R` its expectation is the
cumulative expected loss of `M`. -/
theorem expect_withLoss_counter (M : Machine n) (R : ℕ) (ℓ : LossSeq n) :
    ∀ m, m ≤ R → Pool.P0012.expect (withLoss M R) ℓ m (fun p => ((p.2 : ℕ) : ℝ)) =
      ∑ t ∈ Finset.range m, M.expLoss ℓ t := by
  intro m
  induction m with
  | zero =>
    intro _
    unfold Pool.P0012.expect
    change ∑ p, ((M.init.map fun s => (s, (0 : Fin (R + 1)))) p).toReal * ((p.2 : ℕ) : ℝ) = _
    rw [sum_map_toReal]; simp
  | succ m ih =>
    intro hm
    rw [expect_succ, Finset.sum_range_succ, ← ih (by omega)]
    have hE : M.expLoss ℓ m = Pool.P0012.expect (withLoss M R) ℓ m
        (fun p => ∑ a, (M.act m p.1 a).toReal * ((ℓ m a).toNat : ℝ)) := by
      rw [← augment_expLoss M (Fin (R + 1)) 0 (counterNext M R (fun _ _ _ b _ => b)) ℓ m,
        ← withLoss_eq_augment, expLoss_eq_expect]
    rw [hE, ← expect_add]
    unfold Pool.P0012.expect
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : (withLoss M R).stateDist ℓ m p = 0
    · simp [hp]
    congr 1
    have hc := withLoss_counter_le M R ℓ m p hp
    unfold stepExp
    change ∑ a, (M.act m p.1 a).toReal * ∑ q, (((M.next m p.1 a (ℓ m a)).map
      fun s' => (s', bump R p.2 (ℓ m a))) q).toReal * ((q.2 : ℕ) : ℝ) = _
    have hb : ∀ a, (((bump R p.2 (ℓ m a)) : ℕ) : ℝ) = ((p.2 : ℕ) : ℝ) + ((ℓ m a).toNat : ℝ) := by
      intro a
      unfold bump
      cases ℓ m a
      · simp
      · simp only [ite_true, Bool.toNat_true]
        rw [Nat.min_eq_left (by omega)]; push_cast; ring
    simp only [sum_map_toReal, hb, ← Finset.sum_mul, sum_toReal_pmf, one_mul, mul_add,
      Finset.sum_add_distrib]

/-- **High-probability regret.** The counter capacity covers the horizon (`H ≤ R`), and on every loss sequence and
every horizon `m ≤ H`, the realized loss of `M` (its ghost counter, which by `expect_withLoss_counter` is the realized
loss because `m ≤ R`) exceeds the loss of arm `i` by at least `B` with probability at most `δ`. Without `H ≤ R` a
saturating counter would make the predicate trivially true (review of revision 1). -/
def WhpRegret (M : Machine n) (R H : ℕ) (i : Fin n) (B δ : ℝ) : Prop :=
  H ≤ R ∧ ∀ (ℓ : LossSeq n) (m : ℕ), m ≤ H →
    probGe (withLoss M R) ℓ m (fun p => ((p.2 : ℕ) : ℝ) - cumLoss ℓ m i) B ≤ δ

/-! ### Lumping -/

/-- **Lumping.** If `π` maps the initial law of `N` to that of `M`, and the kernels of `N` at `x` are pushed by `π`
to the kernels of `M` at `π x`, then the state law of `N` is pushed by `π` to the state law of `M`. -/
theorem stateDist_map_lump (N M : Machine n) (π : N.State → M.State)
    (hinit : N.init.map π = M.init) (hact : ∀ t x, N.act t x = M.act t (π x))
    (hnext : ∀ t x a b, (N.next t x a b).map π = M.next t (π x) a b) (ℓ : LossSeq n) :
    ∀ t, (N.stateDist ℓ t).map π = M.stateDist ℓ t := by
  intro t
  induction t with
  | zero => exact hinit
  | succ t ih =>
    simp only [Machine.stateDist]
    rw [← ih, PMF.map_bind, PMF.bind_map]
    congr 1
    funext x
    simp only [Function.comp_apply, PMF.map_bind, hact, hnext]

theorem probGe_lump (N M : Machine n) (π : N.State → M.State) (ℓ : LossSeq n) (t : ℕ)
    (h : (N.stateDist ℓ t).map π = M.stateDist ℓ t) (f : M.State → ℝ) (c : ℝ) :
    probGe M ℓ t f c = probGe N ℓ t (fun x => f (π x)) c := by
  unfold probGe
  rw [← h, sum_map_toReal]

/-! ### Events and the union bound -/

open Classical in
/-- Probability of an event under the law of the state at round `t`. -/
noncomputable def probP (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (P : M.State → Prop) : ℝ :=
  ∑ s, (M.stateDist ℓ t s).toReal * (if P s then 1 else 0)

lemma probGe_eq_probP (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (f : M.State → ℝ) (c : ℝ) :
    probGe M ℓ t f c = probP M ℓ t (fun s => c ≤ f s) := by
  unfold probGe probP
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1

/-- `probP` with any decidability instance. -/
lemma probP_def (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (P : M.State → Prop) [DecidablePred P] :
    probP M ℓ t P = ∑ s, (M.stateDist ℓ t s).toReal * (if P s then 1 else 0) := by
  unfold probP
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  by_cases h : P s <;> simp [h]

lemma probP_nonneg (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (P : M.State → Prop) : 0 ≤ probP M ℓ t P :=
  Finset.sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

/-- **Union bound** (needed only on the support of the state law). -/
lemma probP_le_add (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (P Q R : M.State → Prop)
    (h : ∀ s, M.stateDist ℓ t s ≠ 0 → P s → Q s ∨ R s) :
    probP M ℓ t P ≤ probP M ℓ t Q + probP M ℓ t R := by
  classical
  unfold probP
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : M.stateDist ℓ t s = 0
  · simp [hs]
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hP : P s
    · rcases h s hs hP with hQ | hR
      · simp only [hP, hQ, if_true]; split_ifs <;> norm_num
      · simp only [hP, hR, if_true]; split_ifs <;> norm_num
    · simp only [hP, if_false]; split_ifs <;> norm_num

lemma probP_mono (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (P Q : M.State → Prop)
    (h : ∀ s, M.stateDist ℓ t s ≠ 0 → P s → Q s) : probP M ℓ t P ≤ probP M ℓ t Q := by
  have := probP_le_add M ℓ t P Q (fun _ => False) (fun s hs hP => Or.inl (h s hs hP))
  have h0 : probP M ℓ t (fun _ => False) = 0 := by simp [probP]
  linarith

lemma probP_lump (N M : Machine n) (π : N.State → M.State) (ℓ : LossSeq n) (t : ℕ)
    (h : (N.stateDist ℓ t).map π = M.stateDist ℓ t) (P : M.State → Prop) :
    probP M ℓ t P = probP N ℓ t (fun x => P (π x)) := by
  classical
  unfold probP
  rw [← h, sum_map_toReal]

/-! ### Subsampled play with a coin-driven ghost -/

/-- Subsampled play of `A` (P0055's `Sub`) with a ghost `g ∈ G` updated by `h t g c` from the round `t` and the
round's coin `c` only (not from the `A`-state, the arm or the loss bit). The `A`-component evolves exactly as in
`Sub A γ` (`SubC_fst`). -/
@[reducible] noncomputable def SubC (A : Machine n) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (G : Type) [Fintype G] (g0 : G) (h : ℕ → G → Bool → G) : Machine n where
  State := A.State × G
  init := A.init.map fun s => (s, g0)
  act _ p := A.act 0 p.1
  next t p a b := (coin γ h0 h1).bind fun c =>
    (if c then A.next 0 p.1 a b else PMF.pure p.1).map fun s' => (s', h t p.2 c)

/-- The ghost along a flag path. -/
def gpath {G : Type} (g0 : G) (h : ℕ → G → Bool → G) (f : ℕ → Bool) : ℕ → G
  | 0 => g0
  | t + 1 => h t (gpath g0 h f t) (f t)

lemma gpath_congr {G : Type} (g0 : G) (h : ℕ → G → Bool → G) {f f' : ℕ → Bool} :
    ∀ t, (∀ k, k < t → f k = f' k) → gpath g0 h f t = gpath g0 h f' t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hk
    simp only [gpath]
    rw [ih (fun k hk' => hk k (by omega)), hk t (by omega)]

section SubC

variable (A : Machine n) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (G : Type) [Fintype G] [DecidableEq G] (g0 : G)
  (h : ℕ → G → Bool → G)

lemma SubC_state : (SubC A γ h0 h1 G g0 h).State = (A.State × G) := rfl
lemma SubC_init : (SubC A γ h0 h1 G g0 h).init = A.init.map fun s => (s, g0) := rfl
lemma SubC_act (t : ℕ) (p : A.State × G) : (SubC A γ h0 h1 G g0 h).act t p = A.act 0 p.1 := rfl
lemma SubC_next (t : ℕ) (p : A.State × G) (a : Fin n) (b : Bool) :
    (SubC A γ h0 h1 G g0 h).next t p a b = (coin γ h0 h1).bind fun c =>
      (if c then A.next 0 p.1 a b else PMF.pure p.1).map fun s' => (s', h t p.2 c) := rfl

lemma map_pair_toReal {α : Type} [Fintype α] (μ : PMF α) (g g' : G) (s' : α) :
    ((μ.map fun s => (s, g)) (s', g')).toReal = (μ s').toReal * (if g' = g then 1 else 0) := by
  rw [PMF.map_apply, tsum_fintype]
  by_cases hg : g' = g
  · subst hg
    rw [Finset.sum_eq_single s' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun b _ => by simp; intro _ h; exact (hg h).elim)]
    simp [hg]

/-- One transition of `SubC`, in real numbers. -/
lemma SubC_kernel_toReal (ℓ : LossSeq n) (t : ℕ) (p : A.State × G) (s' : A.State) (g' : G) :
    (((SubC A γ h0 h1 G g0 h).act t p).bind (fun a => (SubC A γ h0 h1 G g0 h).next t p a (ℓ t a))
        (s', g')).toReal =
      γ * (step0 A (ℓ t) p.1 s').toReal * (if g' = h t p.2 true then 1 else 0) +
        (1 - γ) * ((PMF.pure p.1 : PMF A.State) s').toReal * (if g' = h t p.2 false then 1 else 0) := by
  rw [Pool.P0012.bind_toReal]
  simp only [SubC_act, SubC_next]
  have hin : ∀ a, (((coin γ h0 h1).bind fun c =>
      (if c then A.next 0 p.1 a (ℓ t a) else PMF.pure p.1).map fun s => (s, h t p.2 c)) (s', g')).toReal =
      γ * ((A.next 0 p.1 a (ℓ t a)) s').toReal * (if g' = h t p.2 true then 1 else 0) +
        (1 - γ) * ((PMF.pure p.1 : PMF A.State) s').toReal * (if g' = h t p.2 false then 1 else 0) := by
    intro a
    rw [Pool.P0012.bind_toReal, Fintype.sum_bool, coin_toReal, coin_toReal]
    simp only [ite_true, Bool.false_eq_true, ite_false, map_pair_toReal]
    ring
  simp only [hin]
  unfold step0
  rw [Pool.P0012.bind_toReal]
  set I1 : ℝ := if g' = h t p.2 true then 1 else 0
  set I0 : ℝ := if g' = h t p.2 false then 1 else 0
  set P : ℝ := ((PMF.pure p.1 : PMF A.State) s').toReal
  have e1 : ∀ a, (A.act 0 p.1 a).toReal * (γ * ((A.next 0 p.1 a (ℓ t a)) s').toReal * I1 + (1 - γ) * P * I0) =
      γ * I1 * ((A.act 0 p.1 a).toReal * ((A.next 0 p.1 a (ℓ t a)) s').toReal) +
        (1 - γ) * P * I0 * (A.act 0 p.1 a).toReal := fun a => by ring
  simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_toReal_pmf]
  ring

/-- The per-flag-tuple contribution after one step (the ghost sum collapsed). -/
lemma SubC_collapse (ℓ : LossSeq n) (t : ℕ) (F : Fin t → Bool) (s' : A.State) (g' : G) :
    ∑ s, ∑ g, (wt γ F * ((runF A ℓ (ext F) t) s).toReal * (if g = gpath g0 h (ext F) t then 1 else 0)) *
        (γ * (step0 A (ℓ t) s s').toReal * (if g' = h t g true then 1 else 0) +
          (1 - γ) * ((PMF.pure s : PMF A.State) s').toReal * (if g' = h t g false then 1 else 0)) =
      wt γ (Fin.snoc F true : Fin (t + 1) → Bool) *
          ((runF A ℓ (ext (Fin.snoc F true : Fin (t + 1) → Bool)) (t + 1)) s').toReal *
          (if g' = gpath g0 h (ext (Fin.snoc F true : Fin (t + 1) → Bool)) (t + 1) then 1 else 0) +
        wt γ (Fin.snoc F false : Fin (t + 1) → Bool) *
          ((runF A ℓ (ext (Fin.snoc F false : Fin (t + 1) → Bool)) (t + 1)) s').toReal *
          (if g' = gpath g0 h (ext (Fin.snoc F false : Fin (t + 1) → Bool)) (t + 1) then 1 else 0) := by
  have hc : ∀ b : Bool, runF A ℓ (ext (Fin.snoc F b : Fin (t + 1) → Bool)) t = runF A ℓ (ext F) t :=
    fun b => runF_congr A ℓ t (fun k hk => ext_snoc_lt F b k hk)
  have hg : ∀ b : Bool, gpath g0 h (ext (Fin.snoc F b : Fin (t + 1) → Bool)) (t + 1) =
      h t (gpath g0 h (ext F) t) b := by
    intro b
    simp only [gpath]
    rw [gpath_congr g0 h t (fun k hk => ext_snoc_lt F b k hk), ext_snoc_last]
  simp only [runF, ext_snoc_last, ite_true, Bool.false_eq_true, ite_false, hc, wt_snoc, hg]
  set gp := gpath g0 h (ext F) t
  have hcol : ∀ s, ∑ g, (wt γ F * ((runF A ℓ (ext F) t) s).toReal * (if g = gp then 1 else 0)) *
        (γ * (step0 A (ℓ t) s s').toReal * (if g' = h t g true then 1 else 0) +
          (1 - γ) * ((PMF.pure s : PMF A.State) s').toReal * (if g' = h t g false then 1 else 0)) =
      wt γ F * ((runF A ℓ (ext F) t) s).toReal *
        (γ * (step0 A (ℓ t) s s').toReal * (if g' = h t gp true then 1 else 0) +
          (1 - γ) * ((PMF.pure s : PMF A.State) s').toReal * (if g' = h t gp false then 1 else 0)) := by
    intro s
    rw [Finset.sum_eq_single gp (fun b _ hb => by simp [hb]) (by simp)]
    simp
  simp only [hcol]
  rw [Pool.P0012.bind_toReal]
  set I1 : ℝ := if g' = h t gp true then 1 else 0
  set I0 : ℝ := if g' = h t gp false then 1 else 0
  have hp := sum_mul_pure_toReal (runF A ℓ (ext F) t) s'
  have e : ∀ s, wt γ F * ((runF A ℓ (ext F) t) s).toReal *
      (γ * (step0 A (ℓ t) s s').toReal * I1 + (1 - γ) * ((PMF.pure s : PMF A.State) s').toReal * I0) =
      (wt γ F * γ * I1) * (((runF A ℓ (ext F) t) s).toReal * (step0 A (ℓ t) s s').toReal) +
        (wt γ F * (1 - γ) * I0) * (((runF A ℓ (ext F) t) s).toReal *
          ((PMF.pure s : PMF A.State) s').toReal) := fun s => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hp]
  ring

/-- **Mixture identity for `SubC`.** The law of `(A-state, ghost)` at round `t` is the product-weighted mixture over
flag tuples `F` of the flagged run of `A` paired with the ghost along `F`. -/
theorem stateDist_SubC_toReal (ℓ : LossSeq n) :
    ∀ t (s : A.State) (g : G), (((SubC A γ h0 h1 G g0 h).stateDist ℓ t : PMF (A.State × G)) (s, g)).toReal =
      ∑ F : Fin t → Bool, wt γ F * ((runF A ℓ (ext F) t) s).toReal *
        (if g = gpath g0 h (ext F) t then 1 else 0) := by
  intro t
  induction t with
  | zero =>
    intro s g
    rw [show ((SubC A γ h0 h1 G g0 h).stateDist ℓ 0 : PMF (A.State × G)) = A.init.map fun s => (s, g0) from rfl,
      map_pair_toReal, Fintype.sum_unique]
    simp only [wt, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rfl
  | succ t ih =>
    intro s' g'
    rw [show ((SubC A γ h0 h1 G g0 h).stateDist ℓ (t + 1) : PMF (A.State × G)) =
      ((SubC A γ h0 h1 G g0 h).stateDist ℓ t).bind (fun p =>
        ((SubC A γ h0 h1 G g0 h).act t p).bind fun a => (SubC A γ h0 h1 G g0 h).next t p a (ℓ t a)) from rfl,
      Pool.P0012.bind_toReal]
    have hk : ∀ p : A.State × G, (((SubC A γ h0 h1 G g0 h).stateDist ℓ t : PMF (A.State × G)) p).toReal *
        ((((SubC A γ h0 h1 G g0 h).act t p).bind fun a => (SubC A γ h0 h1 G g0 h).next t p a (ℓ t a))
          (s', g')).toReal =
        (((SubC A γ h0 h1 G g0 h).stateDist ℓ t : PMF (A.State × G)) p).toReal *
          (γ * (step0 A (ℓ t) p.1 s').toReal * (if g' = h t p.2 true then 1 else 0) +
            (1 - γ) * ((PMF.pure p.1 : PMF A.State) s').toReal * (if g' = h t p.2 false then 1 else 0)) :=
      fun p => by rw [SubC_kernel_toReal]
    rw [Finset.sum_congr rfl (fun p _ => hk p), Fintype.sum_prod_type]
    simp only [ih, Finset.sum_mul]
    rw [sum_fin_succ_bool]
    rw [Finset.sum_congr rfl (fun F _ =>
      (SubC_collapse (A := A) (γ := γ) (G := G) (g0 := g0) (h := h) ℓ t F s' g').symm)]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]

end SubC

/-- **`SubC` restricted to its `A`-component is P0055's `Sub`** (the ghost does not influence `A`). Proof from
reviewer C's evidence for P0114 (round 1). -/
theorem SubC_fst (A : Machine n) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (G : Type) [Fintype G] (g0 : G)
    (h : ℕ → G → Bool → G) (ℓ : LossSeq n) (t : ℕ) :
    ((SubC A γ h0 h1 G g0 h).stateDist ℓ t).map Prod.fst = (Sub A γ h0 h1).stateDist ℓ t := by
  refine stateDist_map_lump (SubC A γ h0 h1 G g0 h) (Sub A γ h0 h1) Prod.fst ?_ ?_ ?_ ℓ t
  · change (A.init.map fun s => (s, g0)).map Prod.fst = A.init
    rw [PMF.map_comp]; exact PMF.map_id A.init
  · intro t x; rfl
  · intro t x a b
    change ((coin γ h0 h1).bind fun c =>
      (if c then A.next 0 x.1 a b else PMF.pure x.1).map fun s' => (s', h t x.2 c)).map Prod.fst =
      (coin γ h0 h1).bind fun c => if c then A.next 0 x.1 a b else PMF.pure x.1
    rw [PMF.map_bind]
    congr 1; funext c
    rw [PMF.map_comp]; exact PMF.map_id _

end Pool.P0114
