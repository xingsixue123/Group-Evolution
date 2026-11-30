import Pool.P0044.LowerBound

open Real Finset
open Pool.P0001
open scoped Pool.P0001

namespace Pool.P0044

open Pool.P0035

variable {n : ℕ}

/-- Weight of one round's loss vector: independent coordinates with `P(v i = true) = q i`. -/
noncomputable def rho (q : Fin n → ℝ) (v : Fin n → Bool) : ℝ := ∏ i, bern (q i) (v i)

/-- Weight of a loss table on `m` rounds (independent rounds). -/
noncomputable def wt (q : Fin n → ℝ) {m : ℕ} (ω : Fin m → Fin n → Bool) : ℝ := ∏ t, rho q (ω t)

/-- A loss table on `m` rounds, extended by `false` after round `m`. -/
def ext {m : ℕ} (ω : Fin m → Fin n → Bool) : LossSeq n :=
  fun t i => if h : t < m then ω ⟨t, h⟩ i else false

lemma rho_marginal (q : Fin n → ℝ) (a : Fin n) (g : Bool → ℝ) :
    ∑ v : Fin n → Bool, rho q v * g (v a) = ∑ b, bern (q a) b * g b := by
  classical
  have h := Fintype.prod_sum (fun i (b : Bool) => bern (q i) b * (if i = a then g b else 1))
  have hl : ∏ i, ∑ b, bern (q i) b * (if i = a then g b else 1) = ∑ b, bern (q a) b * g b := by
    rw [Finset.prod_eq_single a]
    · simp
    · intro i _ hi; simp [hi, bern]
    · simp
  rw [hl] at h
  rw [h]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rho, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

lemma sum_rho (q : Fin n → ℝ) : ∑ v : Fin n → Bool, rho q v = 1 := by
  classical
  unfold rho
  rw [← Fintype.prod_sum (fun i b => bern (q i) b)]
  simp [bern]

variable {V : Type*} [Fintype V]

lemma sum_snoc {m : ℕ} (f : (Fin (m + 1) → V) → ℝ) :
    ∑ ω, f ω = ∑ ω : Fin m → V, ∑ v, f (Fin.snoc ω v) := by
  rw [← (Fin.snocEquiv (fun _ => V)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma wt_snoc (q : Fin n → ℝ) {m : ℕ} (ω : Fin m → Fin n → Bool) (v : Fin n → Bool) :
    wt q (Fin.snoc ω v : Fin (m + 1) → Fin n → Bool) = wt q ω * rho q v := by
  unfold wt
  rw [Fin.prod_univ_castSucc]
  simp

lemma ext_snoc_lt {m : ℕ} (ω : Fin m → Fin n → Bool) (v : Fin n → Bool) (t : ℕ) (ht : t < m) :
    ext (Fin.snoc ω v : Fin (m + 1) → Fin n → Bool) t = ext ω t := by
  funext i
  have ht' : t < m + 1 := by omega
  simp only [ext, ht, ht', dif_pos]
  have : (⟨t, ht'⟩ : Fin (m + 1)) = Fin.castSucc ⟨t, ht⟩ := rfl
  rw [this, Fin.snoc_castSucc]

lemma ext_snoc_last {m : ℕ} (ω : Fin m → Fin n → Bool) (v : Fin n → Bool) :
    ext (Fin.snoc ω v : Fin (m + 1) → Fin n → Bool) m = v := by
  funext i
  simp only [ext, Nat.lt_succ_self, dif_pos]
  have : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [this, Fin.snoc_last]

variable (M : Machine n)

lemma stateDist_congr (ℓ ℓ' : LossSeq n) (t : ℕ) (h : ∀ u < t, ℓ u = ℓ' u) :
    M.stateDist ℓ t = M.stateDist ℓ' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Machine.stateDist]
    rw [ih (fun u hu => h u (by omega)), h t (by omega)]

/-- Marginalisation: a quantity that depends only on rounds `< m` has the same average over
tables of length `T ≥ m` as over tables of length `m`. -/
lemma marginalize (q : Fin n → ℝ) (G : LossSeq n → ℝ) (m : ℕ)
    (hG : ∀ ℓ ℓ' : LossSeq n, (∀ u < m, ℓ u = ℓ' u) → G ℓ = G ℓ') :
    ∀ T, m ≤ T → ∑ ω : Fin T → Fin n → Bool, wt q ω * G (ext ω) =
      ∑ ω : Fin m → Fin n → Bool, wt q ω * G (ext ω) := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => rfl
  | succ T hmT ih =>
    rw [sum_snoc, ← ih]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ∀ v, G (ext (Fin.snoc ω v : Fin (T + 1) → Fin n → Bool)) = G (ext ω) := fun v =>
      hG _ _ fun u hu => ext_snoc_lt ω v u (by omega)
    simp_rw [wt_snoc, this, mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_rho, one_mul]

lemma toReal_bind {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑ a, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)]
  simp [ENNReal.toReal_mul]

/-- The state law averaged over random loss tables is the environment state law. -/
lemma avg_stateDist (q : Fin n → ℝ) (m : ℕ) (s : M.State) :
    ∑ ω : Fin m → Fin n → Bool, wt q ω * (M.stateDist (ext ω) m s).toReal = envState M q m s := by
  induction m generalizing s with
  | zero => simp [wt, Machine.stateDist, envState]
  | succ m ih =>
    rw [sum_snoc]
    have hstep : ∀ (ω : Fin m → Fin n → Bool) (v : Fin n → Bool),
        (M.stateDist (ext (Fin.snoc ω v : Fin (m + 1) → Fin n → Bool)) (m + 1) s).toReal =
        ∑ x, (M.stateDist (ext ω) m x).toReal *
          ∑ a, (M.act m x a).toReal * (M.next m x a (v a) s).toReal := by
      intro ω v
      simp only [Machine.stateDist]
      rw [stateDist_congr M _ (ext ω) m (fun u hu => ext_snoc_lt ω v u hu), ext_snoc_last,
        toReal_bind]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [toReal_bind]
    simp_rw [hstep, wt_snoc]
    show _ = ∑ x, envState M q m x * envKer M q m x s
    simp_rw [← ih, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hk : ∀ x, envKer M q m x s =
        ∑ a, (M.act m x a).toReal * ∑ v : Fin n → Bool, rho q v * (M.next m x a (v a) s).toReal := by
      intro x
      unfold envKer
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [rho_marginal q a (fun b => (M.next m x a b s).toReal)]
    simp_rw [hk, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    ring

lemma sum_wt (q : Fin n → ℝ) (m : ℕ) : ∑ ω : Fin m → Fin n → Bool, wt q ω = 1 := by
  induction m with
  | zero => simp [wt]
  | succ m ih =>
    rw [sum_snoc]
    simp_rw [wt_snoc, ← Finset.mul_sum, sum_rho, mul_one]
    exact ih

lemma rho_toNat (q : Fin n → ℝ) (a : Fin n) :
    ∑ v : Fin n → Bool, rho q v * ((v a).toNat : ℝ) = q a := by
  rw [rho_marginal q a (fun b => (b.toNat : ℝ))]
  simp [bern]

lemma armDist_toReal (ℓ : LossSeq n) (t : ℕ) (a : Fin n) :
    (M.armDist ℓ t a).toReal = ∑ x, (M.stateDist ℓ t x).toReal * (M.act t x a).toReal :=
  toReal_bind _ _ _

/-- Average expected loss at round `t < T` against random loss tables. -/
lemma avg_expLoss (q : Fin n → ℝ) (T t : ℕ) (ht : t < T) :
    ∑ ω : Fin T → Fin n → Bool, wt q ω * M.expLoss (ext ω) t =
      ∑ x, envState M q t x * ∑ a, (M.act t x a).toReal * q a := by
  rw [marginalize q (fun ℓ => M.expLoss ℓ t) (t + 1) (fun ℓ ℓ' h => by
    show M.expLoss ℓ t = M.expLoss ℓ' t
    unfold Machine.expLoss Machine.armDist
    rw [stateDist_congr M ℓ ℓ' t (fun u hu => h u (by omega)), h t (by omega)]) T ht]
  rw [sum_snoc]
  have hstep : ∀ (ω : Fin t → Fin n → Bool) (v : Fin n → Bool),
      M.expLoss (ext (Fin.snoc ω v : Fin (t + 1) → Fin n → Bool)) t =
      ∑ a, (∑ x, (M.stateDist (ext ω) t x).toReal * (M.act t x a).toReal) * ((v a).toNat : ℝ) := by
    intro ω v
    simp only [Machine.expLoss]
    rw [ext_snoc_last]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [armDist_toReal, stateDist_congr M _ (ext ω) t (fun u hu => ext_snoc_lt ω v u hu)]
  simp_rw [hstep, wt_snoc]
  simp_rw [← avg_stateDist M q t]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  set F : M.State → ℝ := fun x => (M.stateDist (ext ω) t x).toReal
  set A : M.State → Fin n → ℝ := fun x a => (M.act t x a).toReal
  calc ∑ v : Fin n → Bool, wt q ω * rho q v * ∑ a, ∑ x, F x * A x a * ((v a).toNat : ℝ)
      = ∑ x, ∑ a, ∑ v : Fin n → Bool, wt q ω * F x * A x a * (rho q v * ((v a).toNat : ℝ)) := by
        have e1 : ∀ v : Fin n → Bool, wt q ω * rho q v * ∑ a, ∑ x, F x * A x a * ((v a).toNat : ℝ)
            = ∑ a, ∑ x, wt q ω * F x * A x a * (rho q v * ((v a).toNat : ℝ)) := by
          intro v
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
        rw [Finset.sum_congr rfl fun v _ => e1 v]
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
        rw [Finset.sum_comm]
      _ = ∑ x, ∑ a, wt q ω * F x * A x a * q a := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, rho_toNat]
      _ = ∑ x, wt q ω * F x * ∑ a, A x a * q a := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring

/-- Average loss of arm `j` over `T` rounds. -/
lemma avg_cumLoss (q : Fin n → ℝ) (T : ℕ) (j : Fin n) :
    ∑ ω : Fin T → Fin n → Bool, wt q ω * cumLoss (ext ω) T j = T * q j := by
  unfold cumLoss
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ t ∈ Finset.range T,
      ∑ ω : Fin T → Fin n → Bool, wt q ω * ((ext ω t j).toNat : ℝ) = q j := by
    intro t ht
    rw [marginalize q (fun ℓ => ((ℓ t j).toNat : ℝ)) (t + 1) (fun ℓ ℓ' h => by
      show ((ℓ t j).toNat : ℝ) = ((ℓ' t j).toNat : ℝ)
      rw [h t (by omega)]) T (Finset.mem_range.1 ht)]
    rw [sum_snoc]
    simp_rw [ext_snoc_last, wt_snoc, mul_assoc, ← Finset.mul_sum, rho_toNat, ← Finset.sum_mul,
      sum_wt, one_mul]
  rw [Finset.sum_congr rfl this]
  simp

end Pool.P0044
