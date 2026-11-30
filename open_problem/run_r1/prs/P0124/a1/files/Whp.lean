import Pool.P0114.Basic
import Pool.P0039.Freedman

/-!
# High-probability regret of subsampled play

`Sub A γ` (P0055) plays `A`'s policy on every round and updates `A` only on the rounds whose `γ`-coin is `true`
(the learning rounds). Main result, `whp_Sub`: if `A` is homogeneous and satisfies `WhpRegret A R H i B δA` (on every
loss sequence and every horizon `m ≤ H`, realized loss − `L_i` is `≥ B` w.p. `≤ δA`), then for every loss sequence
and every horizon `t ≤ T ≤ R`, with `H ≥ 2γT + log(1/δ)`,

  `P(realized loss of Sub A γ − L_i(t) ≥ B/γ + (κ₁t/γ + log(1/δ)/κ₁) + (κ₃t/γ + log(1/δ)/κ₃)) ≤ δA + 3δ`

for `0 < κ₁ ≤ 1` and `0 < κ₃ ≤ γ`. `whp_Sub_tuned` takes `κ₁ = κ₃ = √(γ log(1/δ)/T)` (needs `log(1/δ) ≤ γT`), giving
the deviation `4√(T log(1/δ)/γ)`, and states the result as `WhpRegret (Sub A γ) R T i (B/γ + 4√(T log(1/δ)/γ))
(δA + 3δ)`, the same form as the hypothesis, so it can be iterated.

Proof. The analysis machine `Nan` is `Sub` with ghosts: the number `m` of learning rounds, the loss `Ll` of arm `i`
on them, `A`'s realized loss `rL` (A's own counter, updated on learning rounds) and Sub's realized loss `rS`.
Then `rS − L_i = Z₁ + (rL − Ll)/γ + Z₃` with `Z₁ = rS − rL/γ` and `Z₃ = Ll/γ − L_i`. `Z₁`, `Z₃` and `m − γt` are
martingales with conditional variance `≤ 1/γ` (resp. `γ`) per round: P0039's Freedman bound. `rL − Ll` is handled
by the mixture identity `stateDist_SubC_toReal` and P0055's compression `runF_eq_stateDist`: given the coins,
`A` runs on the compressed sequence of learning rounds, where the hypothesis applies.
-/

open Pool.P0001 Pool.P0012 Pool.P0023 Pool.P0055 Finset Real Pool.P0114
open scoped ENNReal

namespace Pool.P0124

variable {n : ℕ}

lemma bump_val (R : ℕ) (g : Fin (R + 1)) (b : Bool) (hg : g.val + 1 ≤ R) :
    ((bump R g b).val : ℝ) = g.val + (if b then 1 else 0) := by
  unfold bump
  cases b
  · simp
  · simp only [ite_true]
    rw [min_eq_left hg]
    push_cast; ring

lemma bump_val_le (R : ℕ) (g : Fin (R + 1)) (b : Bool) : (bump R g b).val ≤ g.val + 1 := by
  unfold bump; cases b <;> simp

lemma clockSucc_val {T : ℕ} (c : Fin (T + 1)) (hc : c.val + 1 ≤ T) : (Machine.clockSucc c).val = c.val + 1 := by
  simp [Machine.clockSucc, hc]

lemma clockSucc_val_le {T : ℕ} (c : Fin (T + 1)) : (Machine.clockSucc c).val ≤ c.val + 1 := by
  unfold Machine.clockSucc; split_ifs <;> simp

/-- Ghost of the learning rounds: their number and the loss of arm `i` on them (saturating at `T`). -/
def lghost (ℓ : LossSeq n) (i : Fin n) (T : ℕ) (t : ℕ) (g : Fin (T + 1) × Fin (T + 1)) (c : Bool) :
    Fin (T + 1) × Fin (T + 1) :=
  if c then (Machine.clockSucc g.1, if ℓ t i then Machine.clockSucc g.2 else g.2) else g

section Machines

variable (A : Machine n) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (R T : ℕ) (ℓ : LossSeq n) (i : Fin n)

/-- Subsampled play of `withLoss A R` with the learning-round ghost. -/
@[reducible] noncomputable def Nin : Machine n :=
  SubC (withLoss A R) γ h0 h1 (Fin (T + 1) × Fin (T + 1)) (0, 0) (lghost ℓ i T)

/-- The analysis machine: `Sub A γ` with the ghosts `rL` (A's realized loss on learning rounds), `(m, Ll)`
(`lghost`) and `rS` (Sub's realized loss). Its projections are `Nin` (`stateDist_fst`) and `withLoss (Sub A γ) R`
(`stateDist_proj`). -/
@[reducible] noncomputable def Nan : Machine n where
  State := ((A.State × Fin (R + 1)) × (Fin (T + 1) × Fin (T + 1))) × Fin (R + 1)
  init := ((A.init.map fun s => (s, (0 : Fin (R + 1)))).map
    fun p => (p, ((0, 0) : Fin (T + 1) × Fin (T + 1)))).map fun y => (y, (0 : Fin (R + 1)))
  act _ x := A.act 0 x.1.1.1
  next t x a b := (coin γ h0 h1).bind fun c =>
    if c then (A.next 0 x.1.1.1 a b).map (fun s' => (((s', bump R x.1.1.2 b), lghost ℓ i T t x.1.2 true),
        bump R x.2 b))
      else PMF.pure ((x.1.1, lghost ℓ i T t x.1.2 false), bump R x.2 b)

/-- The projection to `withLoss (Sub A γ) R`. -/
def proj (x : (Nan A γ h0 h1 R T ℓ i).State) : (withLoss (Sub A γ h0 h1) R).State := (x.1.1.1, x.2)

theorem stateDist_proj (t : ℕ) :
    ((Nan A γ h0 h1 R T ℓ i).stateDist ℓ t).map (proj A γ h0 h1 R T ℓ i) =
      (withLoss (Sub A γ h0 h1) R).stateDist ℓ t := by
  refine stateDist_map_lump (Nan A γ h0 h1 R T ℓ i) (withLoss (Sub A γ h0 h1) R) (proj A γ h0 h1 R T ℓ i)
    ?_ (fun _ _ => rfl) ?_ ℓ t
  · simp only [PMF.map_comp]
    rfl
  · intro t' x a b
    simp only [PMF.map_bind]
    congr 1
    funext c
    cases c
    · simp only [Bool.false_eq_true, ite_false, PMF.pure_map]; rfl
    · simp only [ite_true, PMF.map_comp]
      rfl

theorem stateDist_fst (t : ℕ) :
    ((Nan A γ h0 h1 R T ℓ i).stateDist ℓ t).map Prod.fst = (Nin A γ h0 h1 R T ℓ i).stateDist ℓ t := by
  refine stateDist_map_lump (Nan A γ h0 h1 R T ℓ i) (Nin A γ h0 h1 R T ℓ i) Prod.fst ?_ (fun _ _ => rfl) ?_ ℓ t
  · simp only [PMF.map_comp]
    rfl
  · intro t' x a b
    simp only [PMF.map_bind]
    congr 1
    funext c
    cases c
    · simp only [Bool.false_eq_true, ite_false, PMF.pure_map]
    · simp only [ite_true, PMF.map_comp]
      rfl

/-- The one-step expectation of the analysis machine. -/
lemma stepExp_Nan (t : ℕ) (x : (Nan A γ h0 h1 R T ℓ i).State) (f : (Nan A γ h0 h1 R T ℓ i).State → ℝ) :
    stepExp (Nan A γ h0 h1 R T ℓ i) ℓ t x f =
      ∑ a, (A.act 0 x.1.1.1 a).toReal *
        (γ * ∑ s', (A.next 0 x.1.1.1 a (ℓ t a) s').toReal *
            f (((s', bump R x.1.1.2 (ℓ t a)), lghost ℓ i T t x.1.2 true), bump R x.2 (ℓ t a)) +
          (1 - γ) * f ((x.1.1, lghost ℓ i T t x.1.2 false), bump R x.2 (ℓ t a))) := by
  unfold stepExp
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [show (∑ x', ((Nan A γ h0 h1 R T ℓ i).next t x a (ℓ t a) x').toReal * f x') =
    Pool.P0018.pexp ((Nan A γ h0 h1 R T ℓ i).next t x a (ℓ t a)) f from rfl, Pool.P0018.pexp_bind]
  unfold Pool.P0018.pexp
  rw [Fintype.sum_bool, coin_toReal, coin_toReal]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  congr 1
  · congr 1
    rw [sum_map_toReal]
  · congr 1
    rw [Finset.sum_eq_single ((x.1.1, lghost ℓ i T t x.1.2 false), bump R x.2 (ℓ t a))
      (fun y _ hy => by simp [PMF.pure_apply, hy]) (by simp)]
    simp

/-- For functions of the ghosts only, the inner sum over `A`'s next state is trivial. -/
lemma stepExp_Nan_ghost (t : ℕ) (x : (Nan A γ h0 h1 R T ℓ i).State) (f : (Nan A γ h0 h1 R T ℓ i).State → ℝ)
    (φ : Fin (R + 1) → Fin (T + 1) × Fin (T + 1) → Fin (R + 1) → ℝ) (hf : ∀ y, f y = φ y.1.1.2 y.1.2 y.2) :
    stepExp (Nan A γ h0 h1 R T ℓ i) ℓ t x f =
      ∑ a, (A.act 0 x.1.1.1 a).toReal *
        (γ * φ (bump R x.1.1.2 (ℓ t a)) (lghost ℓ i T t x.1.2 true) (bump R x.2 (ℓ t a)) +
          (1 - γ) * φ x.1.1.2 (lghost ℓ i T t x.1.2 false) (bump R x.2 (ℓ t a))) := by
  rw [stepExp_Nan]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hf]
  congr 2
  rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]

/-- Support of one transition of the analysis machine. -/
lemma Nan_support (t : ℕ) (x : (Nan A γ h0 h1 R T ℓ i).State) (a : Fin n) (b : Bool)
    (x' : (Nan A γ h0 h1 R T ℓ i).State) (hx' : (Nan A γ h0 h1 R T ℓ i).next t x a b x' ≠ 0) :
    (x'.1.1.2 = bump R x.1.1.2 b ∧ x'.1.2 = lghost ℓ i T t x.1.2 true ∧ x'.2 = bump R x.2 b) ∨
      (x'.1.1.2 = x.1.1.2 ∧ x'.1.2 = lghost ℓ i T t x.1.2 false ∧ x'.2 = bump R x.2 b) := by
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hx'
  obtain ⟨c, -, hc⟩ := hx'
  cases c
  · right
    simp only [Bool.false_eq_true, ite_false, PMF.support_pure, Set.mem_singleton_iff] at hc
    subst hc
    exact ⟨rfl, rfl, rfl⟩
  · left
    simp only [ite_true, PMF.support_map, Set.mem_image] at hc
    obtain ⟨s', -, rfl⟩ := hc
    exact ⟨rfl, rfl, rfl⟩

/-- The no-saturation invariant on reachable states, up to round `T`. -/
def Inv (t : ℕ) (x : (Nan A γ h0 h1 R T ℓ i).State) : Prop :=
  t ≤ T → x.1.2.1.val ≤ t ∧ x.1.2.2.val ≤ x.1.2.1.val ∧ x.1.1.2.val ≤ x.1.2.1.val ∧ x.2.val ≤ t

lemma Nan_init_support (x : (Nan A γ h0 h1 R T ℓ i).State) (hx : (Nan A γ h0 h1 R T ℓ i).init x ≠ 0) :
    x.1.1.2 = 0 ∧ x.1.2 = (0, 0) ∧ x.2 = 0 := by
  rw [← PMF.mem_support_iff] at hx
  simp only [PMF.support_map, Set.mem_image] at hx
  obtain ⟨y, ⟨z, ⟨s, -, rfl⟩, rfl⟩, rfl⟩ := hx
  exact ⟨rfl, rfl, rfl⟩

theorem inv_reach (hRT : T ≤ R) : ∀ t x, (Nan A γ h0 h1 R T ℓ i).stateDist ℓ t x ≠ 0 →
    Inv A γ h0 h1 R T ℓ i t x := by
  refine Pool.P0018.stateDist_support_of_invariant _ ℓ _ ?_ ?_
  · intro x hx _
    obtain ⟨h2, h3, h4⟩ := Nan_init_support A γ h0 h1 R T ℓ i x hx
    simp [h2, h3, h4]
  · intro t x hI a _ x' hx' ht
    obtain ⟨hm, hL, hr, hs⟩ := hI (by omega)
    have hb1 := bump_val_le R x.1.1.2 (ℓ t a)
    have hb2 := bump_val_le R x.2 (ℓ t a)
    have hm1 : x.1.2.1.val + 1 ≤ T := by omega
    rcases Nan_support A γ h0 h1 R T ℓ i t x a (ℓ t a) x' hx' with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · have hc1 : (lghost ℓ i T t x.1.2 true).1.val = x.1.2.1.val + 1 := by
        simp only [lghost, ite_true]; exact clockSucc_val _ hm1
      have hc2 : (lghost ℓ i T t x.1.2 true).2.val ≤ x.1.2.2.val + 1 := by
        simp only [lghost, ite_true]; split_ifs
        · exact clockSucc_val_le _
        · omega
      rw [e1, e2, e3]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · have hc : lghost ℓ i T t x.1.2 false = x.1.2 := by simp [lghost]
      rw [e1, e2, e3, hc]
      refine ⟨by omega, hL, hr, by omega⟩

end Machines

/-! ### The three martingale terms -/

section Terms

variable (A : Machine n) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (R T : ℕ) (ℓ : LossSeq n) (i : Fin n)

/-- On reachable states before `T`, the ghost increments are exact. -/
lemma exact_incr (hγ : 0 < γ) (hRT : T ≤ R) (t : ℕ) (ht : t < T) (x : (Nan A γ h0 h1 R T ℓ i).State)
    (hx : (Nan A γ h0 h1 R T ℓ i).stateDist ℓ t x ≠ 0) (b : Bool) :
    ((bump R x.1.1.2 b).val : ℝ) = x.1.1.2.val + (if b then 1 else 0) ∧
    ((bump R x.2 b).val : ℝ) = x.2.val + (if b then 1 else 0) ∧
    ((lghost ℓ i T t x.1.2 true).1.val : ℝ) = x.1.2.1.val + 1 ∧
    ((lghost ℓ i T t x.1.2 true).2.val : ℝ) = x.1.2.2.val + (if ℓ t i then 1 else 0) ∧
    lghost ℓ i T t x.1.2 false = x.1.2 := by
  obtain ⟨hm, hL, hr, hs⟩ := inv_reach A γ h0 h1 R T ℓ i hRT t x hx ht.le
  refine ⟨bump_val R _ b (by omega), bump_val R _ b (by omega), ?_, ?_, by simp [lghost]⟩
  · simp only [lghost, ite_true]; rw [clockSucc_val _ (by omega)]; push_cast; ring
  · simp only [lghost, ite_true]
    split_ifs with h
    · rw [clockSucc_val _ (by omega)]; push_cast; ring
    · simp

/-- `Z₁ = rS − rL/γ`. -/
noncomputable def Z1 (_t : ℕ) (x : (Nan A γ h0 h1 R T ℓ i).State) : ℝ :=
  (x.2.val : ℝ) - (x.1.1.2.val : ℝ) / γ

/-- `Z₃ = Ll/γ − L_i`. -/
noncomputable def Z3 (t : ℕ) (x : (Nan A γ h0 h1 R T ℓ i).State) : ℝ :=
  (x.1.2.2.val : ℝ) / γ - cumLoss ℓ t i

/-- `Zm = m − γ t`. -/
noncomputable def Zm (t : ℕ) (x : (Nan A γ h0 h1 R T ℓ i).State) : ℝ := (x.1.2.1.val : ℝ) - γ * t

lemma bool_cases_real (b : Bool) : (if b then (1 : ℝ) else 0) = 0 ∨ (if b then (1 : ℝ) else 0) = 1 := by
  cases b <;> simp

lemma toNat_eq_ite (b : Bool) : ((b.toNat : ℕ) : ℝ) = if b then 1 else 0 := by cases b <;> simp

theorem freedman_Z1 (hγ : 0 < γ) (hRT : T ≤ R) {t : ℕ} (htT : t ≤ T) {κ δ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ : 0 < δ) :
    probGe (Nan A γ h0 h1 R T ℓ i) ℓ t (fun x => Z1 A h0 h1 R T ℓ i t x - κ * (t / γ))
      (0 + log (1 / δ) / κ) ≤ δ := by
  have hγ' : γ ≠ 0 := hγ.ne'
  refine Pool.P0039.freedman_delta _ ℓ (Z1 A h0 h1 R T ℓ i) (fun u _ => u / γ) (fun _ _ => 1 / γ) 0 κ δ hκ hδ
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h2, -, h4⟩ := Nan_init_support A γ h0 h1 R T ℓ i x hx
    simp [Z1, h2, h4]
  · intro u hu x hx a x' _ hx'
    obtain ⟨e1, e2, -, -, -⟩ := exact_incr A h0 h1 R T ℓ i hγ hRT u (by omega) x hx (ℓ u a)
    rcases Nan_support A γ h0 h1 R T ℓ i u x a (ℓ u a) x' hx' with ⟨f1, -, f3⟩ | ⟨f1, -, f3⟩
    · simp only [Z1, f1, f3, e1, e2]
      have : (if ℓ u a then (1 : ℝ) else 0) * (1 - 1 / γ) ≤ 0 := by
        rcases bool_cases_real (ℓ u a) with h | h <;> rw [h]
        · simp
        · simp only [one_mul, sub_nonpos]; rw [le_div_iff₀ hγ]; linarith
      have e : (x.2.val : ℝ) + (if ℓ u a then 1 else 0) - ((x.1.1.2.val : ℝ) + (if ℓ u a then 1 else 0)) / γ -
          ((x.2.val : ℝ) - (x.1.1.2.val : ℝ) / γ) = (if ℓ u a then (1 : ℝ) else 0) * (1 - 1 / γ) := by
        field_simp; ring
      rw [e]; nlinarith
    · simp only [Z1, f1, f3, e2]
      have e : (x.2.val : ℝ) + (if ℓ u a then 1 else 0) - (x.1.1.2.val : ℝ) / γ -
          ((x.2.val : ℝ) - (x.1.1.2.val : ℝ) / γ) = (if ℓ u a then (1 : ℝ) else 0) := by ring
      rw [e]
      rcases bool_cases_real (ℓ u a) with h | h <;> rw [h] <;> nlinarith
  · intro u _ x _ a x' _ _
    simp only [Nat.cast_add, Nat.cast_one]
    rw [add_div]; ring_nf; rfl
  · intro u hu x hx
    rw [stepExp_Nan_ghost A γ h0 h1 R T ℓ i u x (fun s' => Z1 A h0 h1 R T ℓ i (u + 1) s' - Z1 A h0 h1 R T ℓ i u x)
      (fun rL _ rS => ((rS.val : ℝ) - (rL.val : ℝ) / γ) - ((x.2.val : ℝ) - (x.1.1.2.val : ℝ) / γ)) (fun y => rfl)]
    refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
    obtain ⟨e1, e2, -, -, -⟩ := exact_incr A h0 h1 R T ℓ i hγ hRT u (by omega) x hx (ℓ u a)
    rw [e1, e2]
    field_simp
    ring
  · intro u hu x hx
    rw [stepExp_Nan_ghost A γ h0 h1 R T ℓ i u x (fun s' => (Z1 A h0 h1 R T ℓ i (u + 1) s' - Z1 A h0 h1 R T ℓ i u x) ^ 2)
      (fun rL _ rS => (((rS.val : ℝ) - (rL.val : ℝ) / γ) - ((x.2.val : ℝ) - (x.1.1.2.val : ℝ) / γ)) ^ 2)
      (fun y => rfl)]
    calc _ ≤ ∑ a, (A.act 0 x.1.1.1 a).toReal * (1 / γ) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          obtain ⟨e1, e2, -, -, -⟩ := exact_incr A h0 h1 R T ℓ i hγ hRT u (by omega) x hx (ℓ u a)
          rw [e1, e2]
          have k : ∀ c : ℝ, (c = 0 ∨ c = 1) → γ * ((x.2.val + c - (x.1.1.2.val + c) / γ) -
              (x.2.val - x.1.1.2.val / γ)) ^ 2 + (1 - γ) * ((x.2.val + c - x.1.1.2.val / γ) -
              (x.2.val - x.1.1.2.val / γ)) ^ 2 ≤ 1 / γ := by
            intro c hc
            have e : γ * ((x.2.val + c - (x.1.1.2.val + c) / γ) - (x.2.val - x.1.1.2.val / γ)) ^ 2 +
                (1 - γ) * ((x.2.val + c - x.1.1.2.val / γ) - (x.2.val - x.1.1.2.val / γ)) ^ 2 =
                c ^ 2 * ((1 - γ) / γ) := by field_simp; ring
            rw [e]
            rcases hc with rfl | rfl
            · simp; positivity
            · rw [one_pow, one_mul]; apply div_le_div_of_nonneg_right (by linarith) hγ.le
          exact k _ (bool_cases_real (ℓ u a))
      _ = 1 / γ := by rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]

theorem freedman_Z3 (hγ : 0 < γ) (hRT : T ≤ R) {t : ℕ} (htT : t ≤ T) {κ δ : ℝ} (hκ : 0 < κ) (hκγ : κ ≤ γ)
    (hδ : 0 < δ) :
    probGe (Nan A γ h0 h1 R T ℓ i) ℓ t (fun x => Z3 A h0 h1 R T ℓ i t x - κ * (t / γ))
      (0 + log (1 / δ) / κ) ≤ δ := by
  refine Pool.P0039.freedman_delta _ ℓ (Z3 A h0 h1 R T ℓ i) (fun u _ => u / γ) (fun _ _ => 1 / γ) 0 κ δ hκ hδ
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨-, h3, -⟩ := Nan_init_support A γ h0 h1 R T ℓ i x hx
    simp [Z3, h3, cumLoss]
  · intro u hu x hx a x' _ hx'
    obtain ⟨-, -, -, e4, e5⟩ := exact_incr A h0 h1 R T ℓ i hγ hRT u (by omega) x hx (ℓ u a)
    rcases Nan_support A γ h0 h1 R T ℓ i u x a (ℓ u a) x' hx' with ⟨-, f2, -⟩ | ⟨-, f2, -⟩
    · simp only [Z3, f2, e4, cumLoss_succ', toNat_eq_ite]
      have e : ((x.1.2.2.val : ℝ) + (if ℓ u i then 1 else 0)) / γ - (cumLoss ℓ u i + (if ℓ u i then 1 else 0)) -
          ((x.1.2.2.val : ℝ) / γ - cumLoss ℓ u i) = (if ℓ u i then (1 : ℝ) else 0) * (1 / γ - 1) := by
        field_simp; ring
      rw [e]
      have hg1 : 0 ≤ 1 / γ - 1 := by rw [sub_nonneg, le_div_iff₀ hγ]; linarith
      have hk : κ * (1 / γ - 1) ≤ 1 := by
        calc κ * (1 / γ - 1) ≤ γ * (1 / γ - 1) := mul_le_mul_of_nonneg_right hκγ hg1
          _ = 1 - γ := by field_simp
          _ ≤ 1 := by linarith
      rcases bool_cases_real (ℓ u i) with h | h <;> rw [h]
      · simp
      · rw [one_mul]; exact hk
    · simp only [Z3, f2, e5, cumLoss_succ', toNat_eq_ite]
      have e : (x.1.2.2.val : ℝ) / γ - (cumLoss ℓ u i + (if ℓ u i then 1 else 0)) -
          ((x.1.2.2.val : ℝ) / γ - cumLoss ℓ u i) = -(if ℓ u i then (1 : ℝ) else 0) := by ring
      rw [e]
      rcases bool_cases_real (ℓ u i) with h | h <;> rw [h] <;> nlinarith
  · intro u _ x _ a x' _ _
    simp only [Nat.cast_add, Nat.cast_one]
    rw [add_div]; ring_nf; rfl
  · intro u hu x hx
    rw [stepExp_Nan_ghost A γ h0 h1 R T ℓ i u x (fun s' => Z3 A h0 h1 R T ℓ i (u + 1) s' - Z3 A h0 h1 R T ℓ i u x)
      (fun (_ : Fin (R + 1)) (g : Fin (T + 1) × Fin (T + 1))
          (_ : Fin (R + 1)) => ((g.2.val : ℝ) / γ - cumLoss ℓ (u + 1) i) -
            ((x.1.2.2.val : ℝ) / γ - cumLoss ℓ u i))
      (fun y => rfl)]
    refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
    obtain ⟨-, -, -, e4, e5⟩ := exact_incr A h0 h1 R T ℓ i hγ hRT u (by omega) x hx (ℓ u a)
    simp only [e4, e5, cumLoss_succ', toNat_eq_ite]
    field_simp
    ring
  · intro u hu x hx
    rw [stepExp_Nan_ghost A γ h0 h1 R T ℓ i u x (fun s' => (Z3 A h0 h1 R T ℓ i (u + 1) s' - Z3 A h0 h1 R T ℓ i u x) ^ 2)
      (fun (_ : Fin (R + 1)) (g : Fin (T + 1) × Fin (T + 1))
          (_ : Fin (R + 1)) => (((g.2.val : ℝ) / γ - cumLoss ℓ (u + 1) i) -
            ((x.1.2.2.val : ℝ) / γ - cumLoss ℓ u i)) ^ 2)
      (fun y => rfl)]
    calc _ ≤ ∑ a, (A.act 0 x.1.1.1 a).toReal * (1 / γ) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          obtain ⟨-, -, -, e4, e5⟩ := exact_incr A h0 h1 R T ℓ i hγ hRT u (by omega) x hx (ℓ u a)
          simp only [e4, e5, cumLoss_succ', toNat_eq_ite]
          have k : ∀ c : ℝ, (c = 0 ∨ c = 1) → γ * (((x.1.2.2.val + c) / γ - (cumLoss ℓ u i + c)) -
              (x.1.2.2.val / γ - cumLoss ℓ u i)) ^ 2 + (1 - γ) * ((x.1.2.2.val / γ - (cumLoss ℓ u i + c)) -
              (x.1.2.2.val / γ - cumLoss ℓ u i)) ^ 2 ≤ 1 / γ := by
            intro c hc
            have e : γ * (((x.1.2.2.val + c) / γ - (cumLoss ℓ u i + c)) - (x.1.2.2.val / γ - cumLoss ℓ u i)) ^ 2 +
                (1 - γ) * ((x.1.2.2.val / γ - (cumLoss ℓ u i + c)) - (x.1.2.2.val / γ - cumLoss ℓ u i)) ^ 2 =
                c ^ 2 * ((1 - γ) / γ) := by field_simp; ring
            rw [e]
            rcases hc with rfl | rfl
            · simp; positivity
            · rw [one_pow, one_mul]; apply div_le_div_of_nonneg_right (by linarith) hγ.le
          exact k _ (bool_cases_real (ℓ u i))
      _ = 1 / γ := by rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]

theorem freedman_Zm (hγ : 0 < γ) (hRT : T ≤ R) {t : ℕ} (htT : t ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    probGe (Nan A γ h0 h1 R T ℓ i) ℓ t (fun x => Zm A h0 h1 R T ℓ i t x - 1 * (γ * t))
      (0 + log (1 / δ) / 1) ≤ δ := by
  refine Pool.P0039.freedman_delta _ ℓ (Zm A h0 h1 R T ℓ i) (fun u _ => γ * u) (fun _ _ => γ) 0 1 δ one_pos hδ
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨-, h3, -⟩ := Nan_init_support A γ h0 h1 R T ℓ i x hx
    simp [Zm, h3]
  · intro u hu x hx a x' _ hx'
    obtain ⟨-, -, e3, -, e5⟩ := exact_incr A h0 h1 R T ℓ i hγ hRT u (by omega) x hx (ℓ u a)
    rcases Nan_support A γ h0 h1 R T ℓ i u x a (ℓ u a) x' hx' with ⟨-, f2, -⟩ | ⟨-, f2, -⟩
    · simp only [Zm, f2, e3]; push_cast; nlinarith
    · simp only [Zm, f2, e5]; push_cast; nlinarith
  · intro u _ x _ a x' _ _
    push_cast; ring_nf; rfl
  · intro u hu x hx
    rw [stepExp_Nan_ghost A γ h0 h1 R T ℓ i u x (fun s' => Zm A h0 h1 R T ℓ i (u + 1) s' - Zm A h0 h1 R T ℓ i u x)
      (fun (_ : Fin (R + 1)) (g : Fin (T + 1) × Fin (T + 1))
          (_ : Fin (R + 1)) => ((g.1.val : ℝ) - γ * ((u + 1 : ℕ) : ℝ)) -
            ((x.1.2.1.val : ℝ) - γ * u))
      (fun y => rfl)]
    refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
    obtain ⟨-, -, e3, -, e5⟩ := exact_incr A h0 h1 R T ℓ i hγ hRT u (by omega) x hx (ℓ u a)
    simp only [e3, e5]
    push_cast; ring
  · intro u hu x hx
    rw [stepExp_Nan_ghost A γ h0 h1 R T ℓ i u x (fun s' => (Zm A h0 h1 R T ℓ i (u + 1) s' - Zm A h0 h1 R T ℓ i u x) ^ 2)
      (fun (_ : Fin (R + 1)) (g : Fin (T + 1) × Fin (T + 1))
          (_ : Fin (R + 1)) => (((g.1.val : ℝ) - γ * ((u + 1 : ℕ) : ℝ)) -
            ((x.1.2.1.val : ℝ) - γ * u)) ^ 2)
      (fun y => rfl)]
    calc _ ≤ ∑ a, (A.act 0 x.1.1.1 a).toReal * γ := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          obtain ⟨-, -, e3, -, e5⟩ := exact_incr A h0 h1 R T ℓ i hγ hRT u (by omega) x hx (ℓ u a)
          simp only [e3, e5]
          push_cast
          nlinarith
      _ = γ := by rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]

end Terms

end Pool.P0124
