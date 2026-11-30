import Pool.P0181.Proc
import Pool.P0067.SubFixed
import Pool.P0173.StepClass

/-!
# The BASE term of P0181's process is the regret of P0055's subsampled machine (P0166's component C2)

In P0181's round-level process, BASE's state `sB` changes only on BASE rounds (a position coin with `isBase`, of
probability `qB = #{BASE positions}/S`), with BASE's round-`0` rules, and `bPol u` is its policy loss at round `u`.

* `Pool.P0189.hom A`: `A` with its round-`0` rules at every round (what P0181 runs);
  `Pool.P0189.hom_isHomogeneous`; `Pool.P0189.hom_eq_of_coinHom`: `hom A = A` for P0173's `CoinHom A`.
* `Pool.P0189.W`, `Pool.P0189.ext`: prefix weights `Π_j wR (ω j)` (P0181's round-coin weight) and the extension of a
  finite prefix by a default sequence; `Pool.P0189.sum_W_one`; `Pool.P0189.sum_W_marg` (a quantity reading only the
  coins `< u` has the same expectation over prefixes of any length `T ≥ u`).
* **`Pool.P0189.law`**: the law of `(sB_u, fresh action coin)` under P0181's coin weights equals the state law of
  `Sub (hom AB).toMachine qB` (P0055) at round `u` (expectation form, every test function).
* **`Pool.P0189.expLoss_eq`**: `(Sub (hom AB).toMachine qB).expLoss ℓ u = E[bPol u]`.
* **`Pool.P0189.base_term_le`**: over prefixes of length `T`, for every arm `i`,
  `E[Σ_{u<T} (bPol_u − ℓ_u(i))] ≤ regret(Sub …) ≤ (1/qB)·(ρ + T(1+qB)^T/2^{H+1})` when `hom AB`'s regret is `≤ ρ`
  on all prefixes `m ≤ min T H` (P0067's `regret_Sub_le_fixed`).

Needs `0 < S`, `0 < N` (P0181's `condLoss_eq` needs `0 < N` too) and, for the bound, `0 < qB`.
-/

namespace Pool.P0189

open Pool.P0001 Pool.P0050 Pool.P0055 Pool.P0181
open scoped ENNReal

variable {n : ℕ}

/-- The homogeneous version of a coin algorithm (its round-`0` rules at every round), as P0181 runs BASE. -/
@[reducible] def hom (A : CoinAlg n) : CoinAlg n where
  S := A.S
  fS := A.fS
  Y := A.Y
  fY := A.fY
  Z := A.Z
  fZ := A.fZ
  μ := A.μ
  ν := A.ν
  s0 := A.s0
  act _ := A.act 0
  upd _ := A.upd 0

theorem hom_isHomogeneous (A : CoinAlg n) : (hom A).toMachine.IsHomogeneous :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

variable {ι : Type} [LinearOrder ι] [Fintype ι] (P : Par n ι) (ℓ : LossSeq n)

/-- Weight of a finite prefix of round coins. -/
noncomputable def W {u : ℕ} (ω : Fin u → RC P) : ℝ := ∏ j, wR P (ω j)

/-- Extension of a finite prefix by a fixed default sequence. -/
def ext (d : ℕ → RC P) {u : ℕ} (ω : Fin u → RC P) : ℕ → RC P :=
  fun v => if h : v < u then ω ⟨v, h⟩ else d v

/-- Probability of a BASE round. -/
noncomputable def qB : ℝ := ((Finset.univ.filter fun y : Fin P.S => P.isBase y = true).card : ℝ) / P.S

theorem qB_nonneg : 0 ≤ qB P := by unfold qB; positivity

theorem qB_le_one : qB P ≤ 1 := by
  unfold qB
  rcases Nat.eq_zero_or_pos P.S with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem W_snoc {u : ℕ} (ω : Fin u → RC P) (rc : RC P) : W P (Fin.snoc ω rc) = W P ω * wR P rc := by
  unfold W; rw [Fin.prod_univ_castSucc]; simp

theorem ext_snoc_lt (d : ℕ → RC P) {u : ℕ} (ω : Fin u → RC P) (rc : RC P) :
    Agree P (ext P d (Fin.snoc ω rc : Fin (u + 1) → RC P)) (ext P d ω) u := by
  intro v hv
  simp only [ext, hv, Nat.lt_succ_of_lt hv, dite_true]
  have : (⟨v, Nat.lt_succ_of_lt hv⟩ : Fin (u + 1)) = Fin.castSucc ⟨v, hv⟩ := rfl
  rw [this, Fin.snoc_castSucc]

theorem ext_snoc_last (d : ℕ → RC P) {u : ℕ} (ω : Fin u → RC P) (rc : RC P) :
    ext P d (Fin.snoc ω rc : Fin (u + 1) → RC P) u = rc := by
  simp only [ext, Nat.lt_succ_self, dite_true]
  have : (⟨u, Nat.lt_succ_self u⟩ : Fin (u + 1)) = Fin.last u := rfl
  rw [this, Fin.snoc_last]

/-- Averaging a round coin: a BASE round with probability `qB`. -/
theorem sum_wR_base (hS : 0 < P.S) (hN : 0 < P.N) (G : P.AB.Y → P.AB.Z → ℝ) (H : ℝ) :
    ∑ rc : RC P, wR P rc * (if P.isBase rc.1 then G rc.2.2.1 rc.2.2.2 else H) =
      qB P * ∑ y, ∑ z, (P.AB.μ y).toReal * (P.AB.ν z).toReal * G y z + (1 - qB P) * H := by
  have hS' : (P.S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hN' : (P.N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hμ := Pool.P0050.pmf_sum_toReal P.AB.μ
  have hν := Pool.P0050.pmf_sum_toReal P.AB.ν
  set I := ∑ y, ∑ z, (P.AB.μ y).toReal * (P.AB.ν z).toReal * G y z
  have hH : ∑ y : P.AB.Y, ∑ z : P.AB.Z, (P.AB.μ y).toReal * (P.AB.ν z).toReal * H = H := by
    simp only [← Finset.sum_mul]
    rw [← Finset.sum_mul_sum, hμ, hν, one_mul, one_mul]
  have inner : ∀ b : Bool, ∑ y : P.AB.Y, ∑ z : P.AB.Z,
      (P.AB.μ y).toReal * (P.AB.ν z).toReal * (if b then G y z else H) = if b then I else H := by
    intro b; cases b
    · simpa using hH
    · simp [I]
  have hrow : ∀ y : Fin P.S, ∑ d : Fin P.N, ∑ yb : P.AB.Y, ∑ zb : P.AB.Z,
      wR P (y, d, yb, zb) * (if P.isBase y then G yb zb else H) =
      1 / (P.S : ℝ) * (if P.isBase y then I else H) := by
    intro y
    have : ∀ (d : Fin P.N) (yb : P.AB.Y) (zb : P.AB.Z), wR P (y, d, yb, zb) * (if P.isBase y then G yb zb else H)
        = (1 / (P.S : ℝ) * (1 / P.N)) * ((P.AB.μ yb).toReal * (P.AB.ν zb).toReal *
          (if P.isBase y then G yb zb else H)) := by
      intro d yb zb; simp only [wR]; ring
    simp only [this, ← Finset.mul_sum]
    rw [inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [Fintype.sum_prod_type]
  simp only [hrow, ← Finset.mul_sum]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin P.S)))
    (fun y : Fin P.S => P.isBase y = true)
  have hc' : ((Finset.univ.filter fun y : Fin P.S => ¬ P.isBase y = true).card : ℝ) =
      (P.S : ℝ) - (Finset.univ.filter fun y : Fin P.S => P.isBase y = true).card := by
    have h2 := congrArg (Nat.cast (R := ℝ)) hc
    simp only [Nat.cast_add, Finset.card_univ, Fintype.card_fin] at h2
    linarith
  rw [hc']
  unfold qB
  field_simp

section Law

variable (hS : 0 < P.S) (hN : 0 < P.N) (d : ℕ → RC P)
include hS hN

/-- **The state law of BASE in P0181's process is that of P0055's subsampled machine** (expectation form; the
machine's state also stores the current action coin, which is fresh and independent of BASE's state). -/
theorem law (f : P.AB.S × P.AB.Y → ℝ) : ∀ u,
    ∑ p, (((Sub (hom P.AB).toMachine (qB P) (qB_nonneg P) (qB_le_one P)).stateDist ℓ u : PMF _) p).toReal * f p =
      ∑ ω : Fin u → RC P, W P ω * ∑ y, (P.AB.μ y).toReal * f (sB P ℓ (ext P d ω) u, y) := by
  intro u
  induction u generalizing f with
  | zero =>
    rw [Sub_stateDist_zero]
    change ∑ p, ((P.AB.μ.map fun y => (P.AB.s0, y)) p).toReal * f p = _
    rw [Pool.P0050.sum_map_toReal]
    simp [W, sB]
  | succ u ih =>
    -- the step of `M` at state `q`
    have hstep : ∀ q : (hom P.AB).toMachine.State, ∑ p : (hom P.AB).toMachine.State, ((step0 (hom P.AB).toMachine (ℓ u) q) p).toReal * f p =
        ∑ z, (P.AB.ν z).toReal * ∑ y', (P.AB.μ y').toReal *
          f (P.AB.upd 0 q.1 q.2 (ℓ u (P.AB.act 0 q.1 q.2)) z, y') := by
      intro q
      have := Pool.P0050.stepExp_toMachine (hom P.AB) ℓ u q f
      unfold Pool.P0012.stepExp at this
      unfold step0
      simp only [Pool.P0012.bind_toReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum]
      exact this
    have hpure : ∀ q : (hom P.AB).toMachine.State,
        ∑ p : (hom P.AB).toMachine.State, ((PMF.pure q : PMF (hom P.AB).toMachine.State) p).toReal * f p = f q := by
      intro q
      rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hb; simp [PMF.pure_apply, hb]
      · simp
    have hL : ∑ p : (hom P.AB).toMachine.State,
        (((Sub (hom P.AB).toMachine (qB P) (qB_nonneg P) (qB_le_one P)).stateDist ℓ (u + 1) : PMF _) p).toReal * f p =
        ∑ q : (hom P.AB).toMachine.State, (((Sub (hom P.AB).toMachine (qB P) (qB_nonneg P) (qB_le_one P)).stateDist ℓ u : PMF _) q).toReal *
          (qB P * ∑ z, (P.AB.ν z).toReal * ∑ y', (P.AB.μ y').toReal *
            f (P.AB.upd 0 q.1 q.2 (ℓ u (P.AB.act 0 q.1 q.2)) z, y') + (1 - qB P) * f q) := by
      rw [Sub_stateDist_succ]
      simp only [Pool.P0012.bind_toReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hstep q, ← hpure q, Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [subK_toReal]; ring
    rw [hL]
    -- the induction hypothesis with the averaged test function
    have h := ih (fun q => qB P * ∑ z, (P.AB.ν z).toReal * ∑ y', (P.AB.μ y').toReal *
        f (P.AB.upd 0 q.1 q.2 (ℓ u (P.AB.act 0 q.1 q.2)) z, y') + (1 - qB P) * f q)
    rw [h]
    -- the coin side: split off the last round coin
    rw [Pool.P0050.sum_split]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [W_snoc, mul_assoc, ← Finset.mul_sum]
    congr 1
    have hsB : ∀ rc : RC P, sB P ℓ (ext P d (Fin.snoc ω rc : Fin (u + 1) → RC P)) (u + 1) =
        if P.isBase rc.1 then P.AB.upd 0 (sB P ℓ (ext P d ω) u) rc.2.2.1
          (ℓ u (P.AB.act 0 (sB P ℓ (ext P d ω) u) rc.2.2.1)) rc.2.2.2 else sB P ℓ (ext P d ω) u := by
      intro rc
      have h1 := sB_congr (ℓ := ℓ) u (ext_snoc_lt P d ω rc)
      have h2 := ext_snoc_last P d ω rc
      simp only [sB, h1, h2]
    simp only [hsB]
    have hite : ∀ rc : RC P, (∑ y, (P.AB.μ y).toReal * f (if P.isBase rc.1 then P.AB.upd 0 (sB P ℓ (ext P d ω) u)
          rc.2.2.1 (ℓ u (P.AB.act 0 (sB P ℓ (ext P d ω) u) rc.2.2.1)) rc.2.2.2 else sB P ℓ (ext P d ω) u, y)) =
        if P.isBase rc.1 then (fun yb zb => ∑ y, (P.AB.μ y).toReal *
          f (P.AB.upd 0 (sB P ℓ (ext P d ω) u) yb (ℓ u (P.AB.act 0 (sB P ℓ (ext P d ω) u) yb)) zb, y)) rc.2.2.1 rc.2.2.2
        else ∑ y, (P.AB.μ y).toReal * f (sB P ℓ (ext P d ω) u, y) := by
      intro rc; split_ifs <;> rfl
    simp only [hite]
    have hb := sum_wR_base P hS hN (fun yb zb => ∑ y, (P.AB.μ y).toReal *
          f (P.AB.upd 0 (sB P ℓ (ext P d ω) u) yb (ℓ u (P.AB.act 0 (sB P ℓ (ext P d ω) u) yb)) zb, y))
      (∑ y, (P.AB.μ y).toReal * f (sB P ℓ (ext P d ω) u, y))
    rw [hb]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun y' _ => by ring
    · exact Finset.sum_congr rfl fun y _ => by ring

/-- **Expected loss of the subsampled machine = expected BASE policy loss** of P0181's process at round `u`. -/
theorem expLoss_eq (u : ℕ) :
    (Sub (hom P.AB).toMachine (qB P) (qB_nonneg P) (qB_le_one P)).expLoss ℓ u =
      ∑ ω : Fin u → RC P, W P ω * bPol P ℓ (ext P d ω) u := by
  rw [expLoss_eq_sum]
  have hact : ∀ p : (hom P.AB).toMachine.State, ∑ a, (((hom P.AB).toMachine.act 0 p) a).toReal * ((ℓ u a).toNat : ℝ) =
      ((ℓ u (P.AB.act 0 p.1 p.2)).toNat : ℝ) := by
    intro p
    change ∑ a, ((PMF.pure (P.AB.act 0 p.1 p.2)) a).toReal * ((ℓ u a).toNat : ℝ) = _
    rw [Finset.sum_eq_single (P.AB.act 0 p.1 p.2)]
    · simp
    · intro b _ hb; simp [PMF.pure_apply, hb]
    · simp
  rw [show ∑ p : (hom P.AB).toMachine.State, (((Sub (hom P.AB).toMachine (qB P) (qB_nonneg P) (qB_le_one P)).stateDist ℓ u :
      PMF _) p).toReal * ∑ a, (((hom P.AB).toMachine.act 0 p) a).toReal * ((ℓ u a).toNat : ℝ) =
      ∑ p : (hom P.AB).toMachine.State, (((Sub (hom P.AB).toMachine (qB P) (qB_nonneg P) (qB_le_one P)).stateDist ℓ u :
      PMF _) p).toReal * ((ℓ u (P.AB.act 0 p.1 p.2)).toNat : ℝ) from
    Finset.sum_congr rfl fun p _ => by rw [hact p]]
  rw [law P ℓ hS hN d (fun p => ((ℓ u (P.AB.act 0 p.1 p.2)).toNat : ℝ)) u]
  rfl

/-- The round-coin weights sum to `1`. -/
theorem sum_wR_one : ∑ rc : RC P, wR P rc = 1 := by
  have h := sum_wR_base P hS hN (fun _ _ => (1 : ℝ)) 1
  simp only [mul_one, ite_self] at h
  rw [h]
  have hμ := Pool.P0050.pmf_sum_toReal P.AB.μ
  have hν := Pool.P0050.pmf_sum_toReal P.AB.ν
  rw [← Finset.sum_mul_sum, hμ, hν]; ring

/-- Prefix weights sum to `1`. -/
theorem sum_W_one : ∀ u, ∑ ω : Fin u → RC P, W P ω = 1
  | 0 => by simp [W]
  | u + 1 => by
    rw [Pool.P0050.sum_split, Finset.sum_comm]
    simp only [W_snoc, ← Finset.mul_sum, sum_wR_one P hS hN, mul_one]
    exact sum_W_one u

/-- **Horizon marginalization.** A quantity that reads only the coins of rounds `< u` has the same expectation over
prefixes of any length `T ≥ u`. -/
theorem sum_W_marg (g : (ℕ → RC P) → ℝ) {u : ℕ} (hg : ∀ ω ω', Agree P ω ω' u → g ω = g ω') :
    ∀ T, u ≤ T → ∑ ω : Fin T → RC P, W P ω * g (ext P d ω) = ∑ ω : Fin u → RC P, W P ω * g (ext P d ω) := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => rfl
  | succ T hT ih =>
    rw [Pool.P0050.sum_split, Finset.sum_comm, ← ih]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ∀ rc : RC P, g (ext P d (Fin.snoc ω rc : Fin (T + 1) → RC P)) = g (ext P d ω) :=
      fun rc => hg _ _ ((ext_snoc_lt P d ω rc).mono hT)
    simp only [W_snoc, this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_wR_one P hS hN, mul_one]

/-- `bPol` at round `u` reads only the coins of rounds `< u`. -/
theorem bPol_congr (u : ℕ) : ∀ ω ω', Agree P ω ω' u → bPol P ℓ ω u = bPol P ℓ ω' u := by
  intro ω ω' h
  unfold bPol
  rw [sB_congr (ℓ := ℓ) u h]

/-- **BASE term bridge (P0166's C2).** In P0181's process, over prefixes of length `T`, BASE's policy loss against
any arm `i` is at most the regret of P0055's subsampled machine `Sub (hom AB) qB` over `T` rounds. Any bound on that
regret (P0067's fixed-horizon form, P0055's anytime form, …) then bounds the BASE term. -/
theorem base_term_le_regret (hq : 0 < qB P) (T : ℕ) (i : Fin n) :
    ∑ ω : Fin T → RC P, W P ω * ∑ u ∈ Finset.range T, (bPol P ℓ (ext P d ω) u - ((ℓ u i).toNat : ℝ)) ≤
      regret (Sub (hom P.AB).toMachine (qB P) hq.le (qB_le_one P)) ℓ T := by
  have h1 : ∀ u ∈ Finset.range T, ∑ ω : Fin T → RC P, W P ω * bPol P ℓ (ext P d ω) u =
      (Sub (hom P.AB).toMachine (qB P) hq.le (qB_le_one P)).expLoss ℓ u := by
    intro u hu
    rw [sum_W_marg P hS hN d (fun ω => bPol P ℓ ω u) (bPol_congr P ℓ hS hN u) T (Finset.mem_range.1 hu).le,
      expLoss_eq P ℓ hS hN d u]
  have hL : ∑ ω : Fin T → RC P, W P ω * ∑ u ∈ Finset.range T, (bPol P ℓ (ext P d ω) u - ((ℓ u i).toNat : ℝ)) =
      ∑ u ∈ Finset.range T, (Sub (hom P.AB).toMachine (qB P) hq.le (qB_le_one P)).expLoss ℓ u - cumLoss ℓ T i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold cumLoss
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h1 u hu, ← Finset.sum_mul, sum_W_one P hS hN, one_mul]
  rw [hL]
  unfold regret
  have := bestLoss_le_cumLoss ℓ T i
  linarith

/-- **BASE term with P0067's fixed-horizon bound.** If BASE's homogeneous version has regret `≤ ρ` (`0 ≤ ρ`) on all
prefixes `m ≤ min T H`: `E[Σ_{u<T} (bPol_u − ℓ_u(i))] ≤ (1/qB)·(ρ + T·(1+qB)^T/2^{H+1})`
(`base_term_le_regret` composed with `Pool.P0067.regret_Sub_le_fixed`). -/
theorem base_term_le [NeZero n] (hq : 0 < qB P) (T H : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hR : ∀ (ℓ' : LossSeq n) m, m ≤ T → m ≤ H → regret (hom P.AB).toMachine ℓ' m ≤ ρ) (i : Fin n) :
    ∑ ω : Fin T → RC P, W P ω * ∑ u ∈ Finset.range T, (bPol P ℓ (ext P d ω) u - ((ℓ u i).toNat : ℝ)) ≤
      (1 / qB P) * (ρ + T * ((1 + qB P) ^ T / 2 ^ (H + 1))) :=
  (base_term_le_regret P ℓ hS hN d hq T i).trans
    (Pool.P0067.regret_Sub_le_fixed (hom P.AB).toMachine (hom_isHomogeneous P.AB) hq (qB_le_one P) ℓ T H ρ hρ hR)

end Law

/-- For a homogeneous coin algorithm (P0173's `CoinHom`), `hom A` is `A` itself. -/
theorem hom_eq_of_coinHom (A : CoinAlg n) (h : Pool.P0173.CoinHom A) : hom A = A := by
  have h1 : (fun _ : ℕ => A.act 0) = A.act :=
    funext fun t => funext fun s => funext fun y => (h.1 t s y).symm
  have h2 : (fun _ : ℕ => A.upd 0) = A.upd :=
    funext fun t => funext fun s => funext fun y => funext fun b => funext fun z => (h.2 t s y b z).symm
  unfold hom
  simp only [h1, h2]

end Pool.P0189
