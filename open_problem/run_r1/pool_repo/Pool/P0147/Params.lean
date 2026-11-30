import Pool.P0147.Regret
import Pool.P0121.Proof

/-!
# Concrete parameters for P0128's machine, and the polynomial bound

* `pF n T η`: P0121's threaded schedule (`Dp`, `Btp`, `Lvp`, `Lp`, `Rp`, `Kp`, `levTh`) in P0104's parameter set,
  `θ = 1`, slot capacity `NsF` (P0126's member bound plus one), grid step `δF = 1/NE`, Hedge cap `MMF`.
* `regret_F_le` (Step A): `regret_fom` at these parameters, with P0121's `ps = 1/n`, `q = qp`, `M0p`, `kkp`, `s0p`,
  `Sp`, `ρ = 2` and `x = xF = 4Λ`, padded to horizon `NEp` by P0121's `regret_padZ`; the bound is `FboundF n T η`.
* `FboundF_le` (structural, via the abstract `fb_struct`), then `FboundF_poly`: at `η = ηF n T` (P0121's
  `eta_core`), `FboundF ≤ 3·10^16·√(nT)·Λ^27` (abstract `arithF` plus one lemma per term).
-/

namespace Pool.P0147.Par

open Finset Pool.P0104 Pool.P0121.TPar Pool.P0121.TM

variable (n T : ℕ) [NeZero n]

/-- The slot capacity: P0109/P0126's member bound plus one. -/
def NsF : ℕ := Dp n T * ((s0p n T + Dp n T * Lvp n T * Sp n T) + (Lvp n T - 1) * Sp n T) + Dp n T * s0p n T + 1

theorem NsF_pos : 0 < NsF n T := by unfold NsF; omega

scoped instance NsF_neZero : NeZero (NsF n T) := ⟨(NsF_pos n T).ne'⟩

/-- The width parameter: `x = 4Λ`. -/
noncomputable def xF : ℝ := 4 * Λn n T

/-- Grid step of P0096's finite-precision Hedge. -/
noncomputable def δF : ℝ := 1 / (NEp n T : ℝ)

/-- Hedge grid-sum cap. -/
def MMF : ℕ := NEp n T * NEp n T + NEp n T

/-- **The machine parameters** (P0121's schedule, P0104's fields), for a learning rate `η`. -/
noncomputable def pF (η : ℝ) : Prm n (Cp n (NEp n T) (Dp n T)) where
  E := Pool.P0121.TM.E n (NEp n T) (Dp n T)
  thr0 := thr0 n (NEp n T) (Dp n T)
  arm := arm n (NEp n T) (Dp n T)
  D := Dp n T
  Lv := Lvp n T
  Bt := Btp n T
  lev := Pool.P0085.levTh (Lp n T) (Btp n T)
  θ := 1
  R := Rp n T
  K := Kp n T
  Lf := Lp n T
  L := Lp n T
  η := η
  δ := δF n T
  Ns := NsF n T
  TT := NEp n T
  NN := NEp n T
  MM := MMF n T

scoped instance pF_Ns (η : ℝ) : NeZero (pF n T η).Ns := NsF_neZero n T

section StepA

open Pool.P0128

variable {n T}

/-- The comparator's copies on the grid. -/
noncomputable def cstarF (hn : 2 ≤ n) (hnT : n ≤ T) (i : Fin n) (j a : ℕ) : Cp n (NEp n T) (Dp n T) :=
  Pool.P0121.TA.cop (NEp_pos hn hnT) (Dp_pos (n := n) (T := T)) j a i

theorem pv_pF (η : ℝ) : (pv (pF n T η)).D = Dp n T ∧ (pv (pF n T η)).Lv = Lvp n T ∧ (pv (pF n T η)).Bt = Btp n T ∧
    (pv (pF n T η)).R = Rp n T ∧ (pv (pF n T η)).K = Kp n T ∧ (pv (pF n T η)).Lf = Lp n T ∧
    (pv (pF n T η)).L = Lp n T ∧ (pv (pF n T η)).θ = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hyp_pF (hn : 2 ≤ n) (hnT : n ≤ T) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Pool.P0113.Hyp (pv (pF n T η)) (NEp n T) where
  hD := Dp_pos (n := n) (T := T)
  hLv := by show 0 < Lvp n T; unfold Lvp; omega
  hlev := fun r a => by
    show Pool.P0085.levTh (Lp n T) (Btp n T) r a + 1 < Lvp n T
    have := Pool.P0062.levPR_le (Lp n T) ((a + 1) / Btp n T r - 1)
    unfold Pool.P0085.levTh Lvp; omega
  hL := (NE_lt_Lp (n := n) (T := T)).le
  hTT := le_rfl
  hNN := le_rfl
  hMM := by
    show (NEp n T : ℝ) * (η * 1 / δF n T + 1 / 2) ≤ (MMF n T : ℕ)
    have hNE : (0 : ℝ) < NEp n T := by exact_mod_cast NEp_pos hn hnT
    unfold δF MMF
    push_cast
    rw [div_div_eq_mul_div, div_one, mul_one]
    have h1 : η * (NEp n T : ℝ) ≤ NEp n T := by nlinarith
    nlinarith
  hη := hη0
  hδ := by show 0 < δF n T; unfold δF; have : (0 : ℝ) < NEp n T := by exact_mod_cast NEp_pos hn hnT
           positivity

end StepA

section Bound

open Pool.P0128

/-- The regret bound of `regret_fom` at the concrete parameters. -/
noncomputable def FboundF (η : ℝ) : ℝ :=
  1 + ((((NsF n T) * (pv (pF n T η)).θ + (pv (pF n T η)).R * ((NsF n T) * ((2 * (pv (pF n T η)).L + 1) *
            (Real.log (Fintype.card (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (pv (pF n T η)).L)) + 2 * ((pv (pF n T η)).δ / 2) * (NEp n T)) / (pv (pF n T η)).η)) +
              2 * (NsF n T) * (xF n T)) * ((NEp n T) / (pv (pF n T η)).Bt 0) + (NsF n T) * ((pv (pF n T η)).η / 2) * (NEp n T) +
            2 * Real.sqrt ((NsF n T) * (xF n T)) * ((NEp n T) / Real.sqrt ((pv (pF n T η)).Bt 0))) +
          (((NsF n T) * (pv (pF n T η)).θ + (pv (pF n T η)).R * ((NsF n T) * ((2 * (pv (pF n T η)).L + 1) *
            (Real.log (Fintype.card (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (pv (pF n T η)).L)) + 2 * ((pv (pF n T η)).δ / 2) * (NEp n T)) / (pv (pF n T η)).η)) +
              2 * (NsF n T) * (xF n T)) * 2 + 2 * Real.sqrt ((NsF n T) * (xF n T)) * 2 * Real.sqrt ((pv (pF n T η)).Bt 0) + (NsF n T)) *
            (((pv (pF n T η)).D * (pv (pF n T η)).Lv * ((s0p n T) + (pv (pF n T η)).D * (pv (pF n T η)).Lv * (Sp n T) + 1) : ℝ) /
                ((1 / (n : ℝ)) * (1 - (qp n T)) ^ ((pv (pF n T η)).K * ((pv (pF n T η)).D * (2 * (Lp n T) + (NEp n T) / 2 ^ (Lp n T) + 1)))) +
              (pv (pF n T η)).D * (NEp n T) * ((NEp n T) * (pv (pF n T η)).D * (Real.exp (Real.exp 1 - 1 - (s0p n T + 1))) + (NEp n T) * (pv (pF n T η)).D * ((pv (pF n T η)).Lf + 1) * (pv (pF n T η)).K *
                Pool.P0042.delta (Fintype.card (Cp n (NEp n T) (Dp n T))) (qp n T) (pv (pF n T η)).R (kkp n T) (M0p n T : ℝ))) +
          (NEp n T) * (NsF n T) * (((NEp n T) * (pv (pF n T η)).D * (Real.exp (Real.exp 1 - 1 - (s0p n T + 1))) + (NEp n T) * (pv (pF n T η)).D * ((pv (pF n T η)).Lf + 1) * (pv (pF n T η)).K *
                Pool.P0042.delta (Fintype.card (Cp n (NEp n T) (Dp n T))) (qp n T) (pv (pF n T η)).R (kkp n T) (M0p n T : ℝ)) + (pv (pF n T η)).D * (NEp n T) * ((NEp n T) + 1) * Real.exp (-(xF n T)))) +
        2 * (NEp n T) * ((NEp n T) * (pv (pF n T η)).D * (Real.exp (Real.exp 1 - 1 - (s0p n T + 1))) + (NEp n T) * (pv (pF n T η)).D * ((pv (pF n T η)).Lf + 1) * (pv (pF n T η)).K *
          Pool.P0042.delta (Fintype.card (Cp n (NEp n T) (Dp n T))) (qp n T) (pv (pF n T η)).R (kkp n T) (M0p n T : ℝ))

end Bound

section StepA2

open Pool.P0128

variable {n T}

open Classical in
/-- **Step A**: the concrete one-free-observation machine's regret over `T` is at most `FboundF`. -/
theorem regret_F_le (hn : 2 ≤ n) (hnT : n ≤ T) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (ℓ : Pool.P0001.LossSeq n) :
    (fom (pF n T η) (ps_mem n) (qp_mem n T)).toQ.regret ℓ T ≤ FboundF n T η := by
  have hNE := NEp_pos hn hnT
  have hR1 := Rp_ge n T
  have hD := Dp_pos (n := n) (T := T)
  have hΛ3 := Λn_ge hn hnT
  haveI : Nonempty (Cp n (NEp n T) (Dp n T)) := ⟨⟨0, Nat.mul_pos (Nat.mul_pos hNE hD) (NeZero.pos n)⟩⟩
  have hTm : (NEp n T : ℝ) ≤ 2 ^ (Rp n T - 1) * 1 := by
    rw [mul_one]; exact_mod_cast NE_le_Rp hn hnT
  have hM0 : 16 * (Rp n T : ℝ) ≤ M0p n T := by unfold M0p; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (kkp n T)]
  have hk : 4 * (Rp n T : ℝ) * kkp n T ≤ M0p n T := by unfold M0p; push_cast; nlinarith
  have hp : qp n T * (Real.exp 1 - 1) ≤ 1 / (32 * Rp n T) := by
    unfold qp
    have hQd : (64 : ℝ) * Rp n T ≤ Qd n T := by
      unfold Qd; push_cast
      have h1 : (1 : ℝ) ≤ Kp n T := by
        unfold Kp; have : 1 ≤ 4 * Rp n T * (2 * Λn n T) := by nlinarith
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ Dp n T := by exact_mod_cast hD
      have h3 : (1 : ℝ) ≤ 2 * Lp n T + 1 := by have : (0 : ℝ) ≤ Lp n T := Nat.cast_nonneg _; linarith
      have hR : (0 : ℝ) ≤ Rp n T := Nat.cast_nonneg _
      calc 64 * (Rp n T : ℝ) = 64 * Rp n T * 1 * 1 * 1 := by ring
        _ ≤ 64 * Rp n T * Kp n T * Dp n T * (2 * Lp n T + 1) := by gcongr
    have he : Real.exp 1 - 1 ≤ 2 := by have := Real.exp_one_lt_d9; linarith
    have hR : (1 : ℝ) ≤ Rp n T := by exact_mod_cast hR1
    have hQpos : (0 : ℝ) < Qd n T := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hQpos (by positivity)]
    nlinarith [Real.exp_pos 1]
  have hs : ∀ a r : ℕ, a < NEp n T → r < Dp n T →
      ∑ F ∈ (Finset.univ.filter fun c => Pool.P0121.TM.E n (NEp n T) (Dp n T) c = a ∧
          thr0 n (NEp n T) (Dp n T) c = r).powerset,
        (1 / (n : ℝ)) ^ F.card * (1 - 1 / (n : ℝ)) ^ ((Finset.univ.filter fun c =>
          Pool.P0121.TM.E n (NEp n T) (Dp n T) c = a ∧ thr0 n (NEp n T) (Dp n T) c = r).card - F.card) *
          (if s0p n T < F.card then 1 else 0) ≤ Real.exp (Real.exp 1 - 1 - (s0p n T + 1)) := by
    intro a r ha hr
    refine (Pool.P0063.sample_tail_le (ps_mem n) _ (s0p n T)).trans (le_of_eq ?_)
    congr 1
    have hc : (Finset.univ.filter fun c => Pool.P0121.TM.E n (NEp n T) (Dp n T) c = a ∧
        thr0 n (NEp n T) (Dp n T) c = r).card = n := by
      have := card_entT (n := n) hNE hD ha hr
      convert this
    rw [hc]
    have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hρS : (1 - 1 / (4 * Rp n T : ℝ)) ^ Kp n T * (Sp n T + (s0p n T + Dp n T * Lvp n T * Sp n T)) ≤ Sp n T := by
    have hR : (1 : ℝ) ≤ Rp n T := by exact_mod_cast hR1
    have hx0 : 0 ≤ 1 - 1 / (4 * Rp n T : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hhalf := Pool.P0079.rho_half hR1
    have hpow : (1 - 1 / (4 * Rp n T : ℝ)) ^ Kp n T ≤ (1 / 2) ^ (2 * Λn n T) := by
      unfold Kp
      rw [pow_mul]
      apply pow_le_pow_left₀ (pow_nonneg hx0 _)
      push_cast; linarith
    have hDL : Dp n T * Lvp n T + 2 ≤ 4 ^ Λn n T := by
      have h1 := Dp_le hn hnT
      have h2 : Lvp n T ≤ Λn n T + 2 := by unfold Lvp; have := Lp_le hn hnT; omega
      have h3 := four_pow_ge (Λn n T) (by have := Λn_ge hn hnT; omega)
      have : Dp n T * Lvp n T ≤ Λn n T * (Λn n T + 2) := Nat.mul_le_mul h1 h2
      nlinarith
    have hs0S : (s0p n T : ℝ) ≤ Sp n T := by unfold Sp; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (M0p n T)]
    have hS0 : (0 : ℝ) ≤ Sp n T := Nat.cast_nonneg _
    have hsum : (Sp n T : ℝ) + (s0p n T + Dp n T * Lvp n T * Sp n T) ≤ (Dp n T * Lvp n T + 2 : ℕ) * Sp n T := by
      push_cast; nlinarith
    have h4 : ((Dp n T * Lvp n T + 2 : ℕ) : ℝ) ≤ 4 ^ Λn n T := by exact_mod_cast hDL
    have h5 : ((1 : ℝ) / 2) ^ (2 * Λn n T) * 4 ^ Λn n T = 1 := by
      rw [pow_mul, ← mul_pow]; norm_num
    have hpos : (0 : ℝ) ≤ (1 - 1 / (4 * Rp n T : ℝ)) ^ Kp n T := pow_nonneg hx0 _
    calc (1 - 1 / (4 * Rp n T : ℝ)) ^ Kp n T * (Sp n T + (s0p n T + Dp n T * Lvp n T * Sp n T))
        ≤ (1 - 1 / (4 * Rp n T : ℝ)) ^ Kp n T * (((Dp n T * Lvp n T + 2 : ℕ) : ℝ) * Sp n T) := by gcongr
      _ ≤ ((1 : ℝ) / 2) ^ (2 * Λn n T) * (4 ^ Λn n T * Sp n T) := by gcongr
      _ = Sp n T := by rw [← mul_assoc, h5, one_mul]
  have hps0 : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (2 : ℝ) ≤ n := (by exact_mod_cast hn)
    positivity
  have hq1 : qp n T < 1 := by
    unfold qp
    have : (64 : ℝ) ≤ Qd n T := (by exact_mod_cast Qd_ge n T)
    rw [div_lt_one (by linarith)]; linarith
  have hMS : (M0p n T : ℝ) ≤ Sp n T := by
    unfold Sp; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (s0p n T)]
  have hsl : ((Dp n T : ℕ) : ℝ) * ((s0p n T + (Dp n T : ℕ) * (Lvp n T : ℕ) * Sp n T) + ((Lvp n T - 1 : ℕ) : ℕ) * Sp n T) +
      (Dp n T : ℕ) * s0p n T + 1 ≤ (NsF n T : ℕ) := by
    unfold NsF; push_cast; linarith
  have hx : 0 < xF n T := by unfold xF; have := Λn_ge hn hnT; positivity
  rw [Pool.P0121.TP.regret_padZ _ ℓ (show T ≤ NEp n T + 1 by have := NEp_gt hn hnT; omega)]
  have h := Pool.P0147.MR.regret_fom (pF n T η) (NEp n T) (Pool.P0121.TP.padZ ℓ T)
    (hyp_pF hn hnT hη0.le hη1)
    (fun c => by
      show c.1 / (Dp n T * n) < NEp n T
      have := c.2
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc c.1 < NEp n T * Dp n T * n := this
        _ = NEp n T * (Dp n T * n) := by ring)
    (btHyp hn hnT) (Lsch := Lp n T) rfl (by show Lp n T + 2 ≤ Lvp n T; unfold Lvp; omega) le_rfl
    (by show Btp n T 0 ∣ NEp n T; rw [Btp_zero]; exact B0_dvd)
    (cstarF hn hnT)
    (fun i j a hj hd ha => Pool.P0121.TA.E_cop hNE hD (by have hj' : j ≤ Dp n T - 1 := hj; omega) ha i)
    (fun i j a hj hd ha => Pool.P0121.TA.thr0_cop hNE hD (by have hj' : j ≤ Dp n T - 1 := hj; omega) ha i)
    (fun i j a hj hd ha => Pool.P0121.TA.arm_cop hNE hD (by have hj' : j ≤ Dp n T - 1 := hj; omega) ha i)
    2 (by norm_num) (fun j hj => Btp_ratio j hj) hps0 (ps_mem n).2 (qp_mem n T).1 hq1
    (E_mono n (NEp n T) (Dp n T)) zero_le_one hR1 hη0 hTm (M0p n T) (kkp n T) hM0 hk hp (s0p n T) _ hs
    (Sp n T) hMS hρS hsl hx
  exact h

end StepA2

section StepB

open Pool.P0128

variable {n T}

/-- The `Y`-coefficient bound: `2n + 2(2n·D·Lv·Sb + D·NE·Fb)`. -/
noncomputable def GF (n T : ℕ) [NeZero n] : ℝ :=
  2 * n + 2 * (2 * n * (Dp n T * Lvp n T * Sb n T) + Dp n T * NEp n T * Fbp n T)

/-- The learning rate. -/
noncomputable def ηF (n T : ℕ) [NeZero n] : ℝ := min 1 (Real.sqrt (2 * GF n T * Qp n T / NEp n T))

theorem Fbp_nonneg : 0 ≤ Fbp n T := by
  unfold Fbp
  have h1 : 0 ≤ Pool.P0042.delta (Fintype.card (Cp n (NEp n T) (Dp n T))) (qp n T) (Rp n T) (kkp n T) (M0p n T) :=
    Pool.P0042.delta_nonneg (qp_mem n T).2
  positivity

theorem Sb_nonneg : 0 ≤ Sb n T := Nat.cast_nonneg _

/-- Abstract algebra of the structural bound. -/
theorem fb_struct {N X A Aq NE B n η S2 sB P Z1 Fb DNE E1 E2 : ℝ}
    (hA : A ≤ N * (1 + 2 * X) + N * Aq) (hA0 : 0 ≤ A) (hN0 : 0 ≤ N) (hX0 : 0 ≤ X) (hAq0 : 0 ≤ Aq)
    (hNB : NE / B ≤ 2 * n) (hNB0 : 0 ≤ NE / B) (hS2 : 0 ≤ S2) (hsB : 0 ≤ sB)
    (hP : P + DNE * Fb ≤ Z1) (hP0 : 0 ≤ P + DNE * Fb) :
    1 + ((A * (NE / B) + N * (η / 2) * NE + S2 * (NE / sB)) + (A * 2 + S2 * 2 * sB + N) * (P + DNE * Fb) + E1) +
        E2 ≤
      1 + N * (1 + 2 * X) * (2 * n + 2 * Z1) + N * (Aq * (2 * n + 2 * Z1) + η / 2 * NE) +
        S2 * (NE / sB) + S2 * 2 * sB * Z1 + N * Z1 + E1 + E2 := by
  have hA' : 0 ≤ N * (1 + 2 * X) + N * Aq := by positivity
  have h1 : A * (NE / B) ≤ (N * (1 + 2 * X) + N * Aq) * (2 * n) := mul_le_mul hA hNB hNB0 hA'
  have h2 : (A * 2 + S2 * 2 * sB + N) * (P + DNE * Fb) ≤ ((N * (1 + 2 * X) + N * Aq) * 2 + S2 * 2 * sB + N) * Z1 :=
    mul_le_mul (by linarith) hP hP0 (by positivity)
  have e : (N * (1 + 2 * X) + N * Aq) * (2 * n) + N * (η / 2) * NE + ((N * (1 + 2 * X) + N * Aq) * 2 +
      S2 * 2 * sB + N) * Z1 = N * (1 + 2 * X) * (2 * n + 2 * Z1) + N * (Aq * (2 * n + 2 * Z1) + η / 2 * NE) +
        S2 * 2 * sB * Z1 + N * Z1 := by ring
  linarith

/-- The sampling term: `D·Lv·S/π ≤ 2n·D·Lv·Sb`. -/
theorem pi_term_le (hn : 2 ≤ n) (hnT : n ≤ T) :
    ((Dp n T * Lvp n T * (s0p n T + Dp n T * Lvp n T * Sp n T + 1) : ℝ)) /
      ((1 / (n : ℝ)) * (1 - qp n T) ^ (Kp n T * (Dp n T * (2 * Lp n T + NEp n T / 2 ^ Lp n T + 1)))) ≤
      2 * n * (Dp n T * Lvp n T * Sb n T) := by
  have hh := half_le_pow hn hnT
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set P := (1 - qp n T) ^ (Kp n T * (Dp n T * (2 * Lp n T + NEp n T / 2 ^ Lp n T + 1)))
  have hP : 0 < P := by linarith
  have hpos : 0 < 1 / (n : ℝ) * P := by positivity
  rw [div_le_iff₀ hpos]
  have e : ((Dp n T * Lvp n T * (s0p n T + Dp n T * Lvp n T * Sp n T + 1) : ℝ)) = Dp n T * Lvp n T * Sb n T := by
    unfold Sb; push_cast; ring
  rw [e]
  have h0 : (0 : ℝ) ≤ Dp n T * Lvp n T * Sb n T := by unfold Sb; positivity
  set Y := (Dp n T : ℝ) * Lvp n T * Sb n T
  have e2 : 2 * n * Y * (1 / (n : ℝ) * P) = 2 * P * Y := by field_simp
  rw [e2]
  nlinarith

/-- **Structural bound** (`η` free): the concrete bound is at most
`1 + N(1+2X)·G + N(Q/η·G + η/2·NE) + 2√(NX)·NE/√B₀ + 4√(NX)·√B₀·Z₁ + N·Z₁ + NE·N·(Fb + D·NE·(NE+1)·e^{−X}) + 2·NE·Fb`. -/
theorem FboundF_le (hn : 2 ≤ n) (hnT : n ≤ T) {η : ℝ} (hη : 0 < η) :
    FboundF n T η ≤ 1 + NsF n T * (1 + 2 * xF n T) * GF n T +
      NsF n T * (Qp n T / η * GF n T + η / 2 * NEp n T) +
      2 * Real.sqrt (NsF n T * xF n T) * ((NEp n T : ℝ) / Real.sqrt (Btp n T 0)) +
      2 * Real.sqrt (NsF n T * xF n T) * 2 * Real.sqrt (Btp n T 0) *
        (2 * n * (Dp n T * Lvp n T * Sb n T) + Dp n T * NEp n T * Fbp n T) +
      NsF n T * (2 * n * (Dp n T * Lvp n T * Sb n T) + Dp n T * NEp n T * Fbp n T) +
      NEp n T * NsF n T * (Fbp n T + Dp n T * NEp n T * (NEp n T + 1) * Real.exp (-(xF n T))) +
      2 * NEp n T * Fbp n T := by
  have hNE : (0 : ℝ) < NEp n T := by exact_mod_cast NEp_pos hn hnT
  have hN0 : (0 : ℝ) ≤ NsF n T := Nat.cast_nonneg _
  have hX0 : 0 ≤ xF n T := by unfold xF; positivity
  have hB0 : (0 : ℝ) < Btp n T 0 := by rw [Btp_zero]; exact_mod_cast B0_pos
  have hFb := Fbp_nonneg (n := n) (T := T)
  have hD0 : (0 : ℝ) ≤ Dp n T := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ Rp n T := Nat.cast_nonneg _
  have hlogS : 0 ≤ Real.log (Fintype.card (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T))) := by
    have : Nonempty (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T)) :=
      ⟨(⟨0, Nat.mul_pos (Nat.mul_pos (NEp_pos hn hnT) (Dp_pos (n := n) (T := T))) (NeZero.pos n)⟩, 0,
        ⟨0, Nat.two_pow_pos _⟩)⟩
    exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hQ0 : 0 ≤ Qp n T := by unfold Qp; positivity
  have hδ : 2 * (δF n T / 2) * (NEp n T : ℝ) = 1 := by unfold δF; field_simp
  -- the learner coefficient
  have hA : (NsF n T : ℝ) * 1 + (Rp n T : ℝ) * ((NsF n T : ℝ) * ((2 * (Lp n T : ℝ) + 1) *
      (Real.log (Fintype.card (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T))) +
        2 * (δF n T / 2) * (NEp n T)) / η)) + 2 * (NsF n T) * (xF n T) ≤
      NsF n T * (1 + 2 * xF n T) + NsF n T * (Qp n T / η) := by
    rw [hδ]
    have : (Rp n T : ℝ) * ((NsF n T : ℝ) * ((2 * (Lp n T : ℝ) + 1) *
        (Real.log (Fintype.card (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T))) + 1) / η)) ≤
        NsF n T * (Qp n T / η) := by
      rw [show (Rp n T : ℝ) * ((NsF n T : ℝ) * ((2 * (Lp n T : ℝ) + 1) *
        (Real.log (Fintype.card (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T))) + 1) / η)) =
        (NsF n T : ℝ) * ((Rp n T : ℝ) * (2 * (Lp n T : ℝ) + 1) *
          (Real.log (Fintype.card (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T))) + 1) / η) by ring]
      apply mul_le_mul_of_nonneg_left _ hN0
      apply div_le_div_of_nonneg_right _ hη.le
      unfold Qp
      have : 0 ≤ (Rp n T : ℝ) * (2 * (Lp n T : ℝ) + 1) := by positivity
      nlinarith
    linarith
  have hA0 : 0 ≤ (NsF n T : ℝ) * 1 + (Rp n T : ℝ) * ((NsF n T : ℝ) * ((2 * (Lp n T : ℝ) + 1) *
      (Real.log (Fintype.card (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T))) +
        2 * (δF n T / 2) * (NEp n T)) / η)) + 2 * (NsF n T) * (xF n T) := by
    rw [hδ]; positivity
  have hpi := pi_term_le hn hnT
  have hP0 : 0 ≤ ((Dp n T * Lvp n T * (s0p n T + Dp n T * Lvp n T * Sp n T + 1) : ℝ)) /
      ((1 / (n : ℝ)) * (1 - qp n T) ^ (Kp n T * (Dp n T * (2 * Lp n T + NEp n T / 2 ^ Lp n T + 1)))) +
      Dp n T * NEp n T * Fbp n T := by
    have := half_le_pow hn hnT
    have : 0 ≤ ((Dp n T * Lvp n T * (s0p n T + Dp n T * Lvp n T * Sp n T + 1) : ℝ)) /
      ((1 / (n : ℝ)) * (1 - qp n T) ^ (Kp n T * (Dp n T * (2 * Lp n T + NEp n T / 2 ^ Lp n T + 1)))) := by
      apply div_nonneg (by positivity)
      have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      exact mul_nonneg this (by linarith)
    positivity
  have hNB := NE_div_B0_le hn hnT
  have h := fb_struct (N := (NsF n T : ℝ)) (X := xF n T) (Aq := Qp n T / η) (NE := (NEp n T : ℝ))
    (B := (Btp n T 0 : ℝ)) (n := (n : ℝ)) (η := η) (S2 := 2 * Real.sqrt (NsF n T * xF n T))
    (sB := Real.sqrt (Btp n T 0))
    (Z1 := 2 * n * (Dp n T * Lvp n T * Sb n T) + Dp n T * NEp n T * Fbp n T) (Fb := Fbp n T)
    (DNE := (Dp n T : ℝ) * NEp n T)
    (E1 := NEp n T * NsF n T * (Fbp n T + Dp n T * NEp n T * (NEp n T + 1) * Real.exp (-(xF n T))))
    (E2 := 2 * NEp n T * Fbp n T)
    hA hA0 hN0 hX0 (by positivity) hNB (by positivity) (by positivity) (Real.sqrt_nonneg _)
    (by linarith) hP0
  unfold GF
  exact h

/-- Abstract polynomial bound: every term is `≤ const·√(nT)·Λ^27`. -/
theorem arithF {n s L N X Q G Z1 S2 V W NB BZ E1 E2 : ℝ} (hn1 : 1 ≤ n) (hns : n ≤ s) (hL : 3 ≤ L)
    (hN0 : 0 ≤ N) (hN : N ≤ 10000000 * L ^ 12) (hX0 : 0 ≤ X) (hX : 1 + 2 * X ≤ 9 * L)
    (hG0 : 0 ≤ G) (hG : G ≤ 29000000 * n * L ^ 12) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 36 * L ^ 3)
    (hV : V ≤ W + 2 * Q * G) (hW : W ≤ 65000 * s * L ^ 8) (hS0 : 0 ≤ S2) (hS : S2 ≤ 13000 * L ^ 7)
    (hNB : NB ≤ 2 * s) (hBZ : BZ ≤ 14100000 * s * L ^ 12) (hZ : Z1 ≤ 14100000 * n * L ^ 12)
    (hE1 : E1 ≤ 97 * L ^ 5) (hE2 : E2 ≤ 192 * L ^ 5) :
    1 + N * (1 + 2 * X) * G + N * V + S2 * NB + S2 * 2 * BZ + N * Z1 + N * E1 + E2 ≤
      30000000000000000 * s * L ^ 27 := by
  have hL1 : 1 ≤ L := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have pw : ∀ a b : ℕ, a ≤ b → L ^ a ≤ L ^ b := fun a b h => pow_le_pow_right₀ hL1 h
  have hP : ∀ a : ℕ, a ≤ 27 → L ^ a ≤ s * L ^ 27 := fun a h => by
    have := pw a 27 h; have : 0 ≤ L ^ 27 := by positivity
    nlinarith
  have hnP : ∀ a : ℕ, a ≤ 27 → n * L ^ a ≤ s * L ^ 27 := fun a h => by
    have := pw a 27 h; have : 0 ≤ L ^ a := by positivity
    nlinarith
  have hsP : ∀ a : ℕ, a ≤ 27 → s * L ^ a ≤ s * L ^ 27 := fun a h => mul_le_mul_of_nonneg_left (pw a 27 h) hs0
  have l12 : (0 : ℝ) ≤ L ^ 12 := by positivity
  -- term 1
  have t1 : N * (1 + 2 * X) * G ≤ 10000000 * L ^ 12 * (9 * L) * (29000000 * n * L ^ 12) := by
    apply mul_le_mul (mul_le_mul hN hX (by linarith) (by positivity)) hG hG0 (by positivity)
  have e1 : 10000000 * L ^ 12 * (9 * L) * (29000000 * n * L ^ 12) = 2610000000000000 * (n * L ^ 25) := by ring
  -- term 2
  have hQG : Q * G ≤ 36 * L ^ 3 * (29000000 * n * L ^ 12) := mul_le_mul hQ hG hG0 (by positivity)
  have hV' : V ≤ 65000 * s * L ^ 8 + 2 * (36 * L ^ 3 * (29000000 * n * L ^ 12)) := by linarith
  have hV0 : 0 ≤ 65000 * s * L ^ 8 + 2 * (36 * L ^ 3 * (29000000 * n * L ^ 12)) := by positivity
  have t2 : N * V ≤ 10000000 * L ^ 12 * (65000 * s * L ^ 8 + 2 * (36 * L ^ 3 * (29000000 * n * L ^ 12))) := by
    rcases le_or_gt 0 V with hv | hv
    · exact mul_le_mul hN hV' hv (by positivity)
    · have : N * V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN0 hv.le
      have : 0 ≤ 10000000 * L ^ 12 * (65000 * s * L ^ 8 + 2 * (36 * L ^ 3 * (29000000 * n * L ^ 12))) := by
        positivity
      linarith
  have e2 : 10000000 * L ^ 12 * (65000 * s * L ^ 8 + 2 * (36 * L ^ 3 * (29000000 * n * L ^ 12))) =
      650000000000 * (s * L ^ 20) + 20880000000000000 * (n * L ^ 27) := by ring
  -- term 3
  have t3 : S2 * NB ≤ 13000 * L ^ 7 * (2 * s) := by
    rcases le_or_gt 0 NB with hb | hb
    · exact mul_le_mul hS hNB hb (by positivity)
    · have : S2 * NB ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS0 hb.le
      have : 0 ≤ 13000 * L ^ 7 * (2 * s) := by positivity
      linarith
  have e3 : 13000 * L ^ 7 * (2 * s) = 26000 * (s * L ^ 7) := by ring
  -- term 4
  have t4 : S2 * 2 * BZ ≤ 13000 * L ^ 7 * 2 * (14100000 * s * L ^ 12) := by
    rcases le_or_gt 0 BZ with hb | hb
    · exact mul_le_mul (by linarith) hBZ hb (by positivity)
    · have : S2 * 2 * BZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hb.le
      have : 0 ≤ 13000 * L ^ 7 * 2 * (14100000 * s * L ^ 12) := by positivity
      linarith
  have e4 : 13000 * L ^ 7 * 2 * (14100000 * s * L ^ 12) = 366600000000 * (s * L ^ 19) := by ring
  -- terms 5, 6
  have t5 : N * Z1 ≤ 10000000 * L ^ 12 * (14100000 * n * L ^ 12) := by
    rcases le_or_gt 0 Z1 with hb | hb
    · exact mul_le_mul hN hZ hb (by positivity)
    · have : N * Z1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN0 hb.le
      have : 0 ≤ 10000000 * L ^ 12 * (14100000 * n * L ^ 12) := by positivity
      linarith
  have e5 : 10000000 * L ^ 12 * (14100000 * n * L ^ 12) = 141000000000000 * (n * L ^ 24) := by ring
  have t6 : N * E1 ≤ 10000000 * L ^ 12 * (97 * L ^ 5) := by
    rcases le_or_gt 0 E1 with hb | hb
    · exact mul_le_mul hN hE1 hb (by positivity)
    · have : N * E1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN0 hb.le
      have : 0 ≤ 10000000 * L ^ 12 * (97 * L ^ 5) := by positivity
      linarith
  have e6 : 10000000 * L ^ 12 * (97 * L ^ 5) = 970000000 * L ^ 17 := by ring
  have p1 := hnP 25 (by norm_num)
  have p2 := hsP 20 (by norm_num)
  have p3 := hnP 27 le_rfl
  have p4 := hsP 7 (by norm_num)
  have p5 := hsP 19 (by norm_num)
  have p6 := hnP 24 (by norm_num)
  have p7 := hP 17 (by norm_num)
  have p8 := hP 5 (by norm_num)
  have p9 := hP 0 (by norm_num)
  rw [pow_zero] at p9
  have e : 30000000000000000 * s * L ^ 27 = 30000000000000000 * (s * L ^ 27) := by ring
  rw [e]
  linarith

section StepC

variable (hn : 2 ≤ n) (hnT : n ≤ T)
include hn hnT

theorem NsF_le : (NsF n T : ℝ) ≤ 10000000 * (Λn n T : ℝ) ^ 12 := by
  obtain ⟨hD, hL, hR, hLv, hK, hQd, hkk, hM0, hs0, hS, hNs⟩ := params_poly hn hnT
  have hΛ : (3 : ℝ) ≤ Λn n T := by exact_mod_cast Λn_ge hn hnT
  set Λ := (Λn n T : ℝ)
  have hnat : NsF n T ≤ Dp n T * ((s0p n T + Dp n T * Lvp n T * Sp n T) + Lvp n T * Sp n T) + Dp n T * s0p n T + 1 := by
    unfold NsF
    have : (Lvp n T - 1) * Sp n T ≤ Lvp n T * Sp n T := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have := Nat.mul_le_mul_left (Dp n T) (Nat.add_le_add_left this (s0p n T + Dp n T * Lvp n T * Sp n T))
    omega
  have h := (Nat.cast_le (α := ℝ)).2 hnat
  push_cast at h
  have h1 : (0 : ℝ) ≤ Dp n T := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ Lvp n T := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ s0p n T := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ Sp n T := Nat.cast_nonneg _
  have hDL : (Dp n T : ℝ) * Lvp n T ≤ 2 * Λ ^ 2 := by nlinarith
  have hLS : (Lvp n T : ℝ) * Sp n T ≤ 2 * Λ * (1700000 * Λ ^ 8) := by gcongr
  have hDLS : (Dp n T : ℝ) * Lvp n T * Sp n T ≤ 2 * Λ ^ 2 * (1700000 * Λ ^ 8) := by gcongr
  have hin : (s0p n T : ℝ) + Dp n T * Lvp n T * Sp n T + Lvp n T * Sp n T ≤
      5 * Λ + 2 * Λ ^ 2 * (1700000 * Λ ^ 8) + 2 * Λ * (1700000 * Λ ^ 8) := by linarith
  have hin0 : (0 : ℝ) ≤ s0p n T + Dp n T * Lvp n T * Sp n T + Lvp n T * Sp n T := by positivity
  have e1 : (Dp n T : ℝ) * (s0p n T + Dp n T * Lvp n T * Sp n T + Lvp n T * Sp n T) ≤
      Λ * (5 * Λ + 2 * Λ ^ 2 * (1700000 * Λ ^ 8) + 2 * Λ * (1700000 * Λ ^ 8)) := by gcongr
  have e2 : (Dp n T : ℝ) * s0p n T ≤ Λ * (5 * Λ) := by gcongr
  have p2 := pow_mono_Λ hn hnT (show 2 ≤ 12 by norm_num)
  have p10 := pow_mono_Λ hn hnT (show 10 ≤ 12 by norm_num)
  have p11 := pow_mono_Λ hn hnT (show 11 ≤ 12 by norm_num)
  have p0 := pow_mono_Λ hn hnT (show 0 ≤ 12 by norm_num)
  simp only [pow_zero] at p0
  have e3 : Λ * (5 * Λ + 2 * Λ ^ 2 * (1700000 * Λ ^ 8) + 2 * Λ * (1700000 * Λ ^ 8)) + Λ * (5 * Λ) + 1 =
      10 * Λ ^ 2 + 3400000 * Λ ^ 11 + 3400000 * Λ ^ 10 + 1 := by ring
  have : (NsF n T : ℝ) ≤ 10 * Λ ^ 2 + 3400000 * Λ ^ 11 + 3400000 * Λ ^ 10 + 1 := by
    rw [← e3]; linarith
  linarith

theorem exp_xF_le : Real.exp (-(xF n T)) ≤ 1 / ((NEp n T : ℝ) + 1) ^ 4 := by
  have hNE1 : ((NEp n T : ℝ) + 1) ≤ Real.exp (Λn n T) := by
    have h1 : ((NEp n T + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Λn n T := by exact_mod_cast NE1_le hn hnT
    have h2 : (2 : ℝ) ^ Λn n T ≤ Real.exp 1 ^ Λn n T :=
      pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (1 : ℝ); linarith) _
    rw [← Real.exp_nat_mul, mul_one] at h2
    push_cast at h1; linarith
  have h4 : ((NEp n T : ℝ) + 1) ^ 4 ≤ Real.exp (xF n T) := by
    have := pow_le_pow_left₀ (by positivity) hNE1 4
    rw [← Real.exp_nat_mul] at this
    unfold xF; push_cast at this ⊢; linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h4

theorem ηF_pos : 0 < ηF n T := by
  have hNE : (0 : ℝ) < NEp n T := by exact_mod_cast NEp_pos hn hnT
  have hG : 0 < GF n T := by
    unfold GF
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) < n := by linarith
    have := Fbp_nonneg (n := n) (T := T)
    have : (0 : ℝ) ≤ Sb n T := Nat.cast_nonneg _
    positivity
  have hQ : 0 < Qp n T := by
    unfold Qp
    have : Nonempty (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T)) :=
      ⟨(⟨0, Nat.mul_pos (Nat.mul_pos (NEp_pos hn hnT) (Dp_pos (n := n) (T := T))) (NeZero.pos n)⟩, 0,
        ⟨0, Nat.two_pow_pos _⟩)⟩
    have := Real.log_nonneg (show (1 : ℝ) ≤ Fintype.card (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T)) by
      exact_mod_cast Fintype.card_pos)
    have : (1 : ℝ) ≤ Rp n T := by exact_mod_cast Rp_ge n T
    positivity
  unfold ηF
  exact lt_min one_pos (Real.sqrt_pos.2 (by positivity))

theorem Λ_one : (1 : ℝ) ≤ Λn n T := by
  have : (3 : ℝ) ≤ Λn n T := by exact_mod_cast Λn_ge hn hnT
  linarith

theorem DLvSb_le : (Dp n T : ℝ) * Lvp n T * Sb n T ≤ 7000000 * (Λn n T : ℝ) ^ 12 := by
  obtain ⟨hD, hL, hR, hLv, hK, hQd, hkk, hM0, hs0, hS, hNs⟩ := params_poly hn hnT
  have hD0 : (0 : ℝ) ≤ Dp n T := Nat.cast_nonneg _
  have hLv0 : (0 : ℝ) ≤ Lvp n T := Nat.cast_nonneg _
  have hSb0 : (0 : ℝ) ≤ Sb n T := Nat.cast_nonneg _
  have hDL : (Dp n T : ℝ) * Lvp n T ≤ 2 * (Λn n T : ℝ) ^ 2 := by nlinarith
  have := Sb_le hn hnT
  calc (Dp n T : ℝ) * Lvp n T * Sb n T ≤ 2 * (Λn n T : ℝ) ^ 2 * (3500000 * (Λn n T : ℝ) ^ 10) :=
        mul_le_mul hDL this hSb0 (by positivity)
    _ = 7000000 * (Λn n T : ℝ) ^ 12 := by ring

theorem NEFb_le : (NEp n T : ℝ) * Fbp n T ≤ 96 * (Λn n T : ℝ) ^ 4 := by
  obtain ⟨hD, hL, hR, hLv, hK, hQd, hkk, hM0, hs0, hS, hNs⟩ := params_poly hn hnT
  have hΛ : (3 : ℝ) ≤ Λn n T := by exact_mod_cast Λn_ge hn hnT
  have hNE0 : (0 : ℝ) < NEp n T := by exact_mod_cast NEp_pos hn hnT
  have hFb := Fbp_le hn hnT
  have hNEsq : (NEp n T : ℝ) / ((NEp n T : ℝ) + 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hDLK : 3 * (Dp n T : ℝ) * (Lp n T + 1) * Kp n T ≤ 3 * (Λn n T : ℝ) * (2 * Λn n T) * (16 * (Λn n T : ℝ) ^ 2) := by
    have : (Lp n T : ℝ) + 1 ≤ 2 * Λn n T := by linarith
    gcongr
  calc (NEp n T : ℝ) * Fbp n T ≤ NEp n T * (3 * Dp n T * (Lp n T + 1) * Kp n T / ((NEp n T : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hFb hNE0.le
    _ = 3 * Dp n T * (Lp n T + 1) * Kp n T * ((NEp n T : ℝ) / ((NEp n T : ℝ) + 1) ^ 2) := by ring
    _ ≤ 3 * Dp n T * (Lp n T + 1) * Kp n T * 1 := mul_le_mul_of_nonneg_left hNEsq (by positivity)
    _ ≤ 3 * (Λn n T : ℝ) * (2 * Λn n T) * (16 * (Λn n T : ℝ) ^ 2) := by linarith
    _ = 96 * (Λn n T : ℝ) ^ 4 := by ring

theorem DNEFb_le : (Dp n T : ℝ) * NEp n T * Fbp n T ≤ 96 * (Λn n T : ℝ) ^ 5 := by
  obtain ⟨hD, -⟩ := params_poly hn hnT
  have hΛ : (3 : ℝ) ≤ Λn n T := by exact_mod_cast Λn_ge hn hnT
  have h := NEFb_le hn hnT
  have : (Dp n T : ℝ) * (NEp n T * Fbp n T) ≤ Λn n T * (96 * (Λn n T : ℝ) ^ 4) :=
    mul_le_mul hD h (by have := Fbp_nonneg (n := n) (T := T); positivity) (by linarith)
  calc (Dp n T : ℝ) * NEp n T * Fbp n T = (Dp n T : ℝ) * (NEp n T * Fbp n T) := by ring
    _ ≤ Λn n T * (96 * (Λn n T : ℝ) ^ 4) := this
    _ = 96 * (Λn n T : ℝ) ^ 5 := by ring

theorem Z1_le : 2 * n * (Dp n T * Lvp n T * Sb n T) + Dp n T * NEp n T * Fbp n T ≤
    14100000 * n * (Λn n T : ℝ) ^ 12 := by
  have hΛ : (1 : ℝ) ≤ Λn n T := Λ_one hn hnT
  have h5 := pow_le_pow_right₀ hΛ (show 5 ≤ 12 by norm_num)
  have h1 := DLvSb_le hn hnT
  have h2 := DNEFb_le hn hnT
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : 2 * (n : ℝ) * (Dp n T * Lvp n T * Sb n T) ≤ 2 * n * (7000000 * (Λn n T : ℝ) ^ 12) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have : (0 : ℝ) ≤ (Λn n T : ℝ) ^ 12 := by positivity
  nlinarith

theorem Z1_nonneg : 0 ≤ 2 * n * (Dp n T * Lvp n T * Sb n T) + Dp n T * NEp n T * Fbp n T := by
  have := Fbp_nonneg (n := n) (T := T)
  have : (0 : ℝ) ≤ Sb n T := Nat.cast_nonneg _
  positivity

theorem GF_le : GF n T ≤ 29000000 * n * (Λn n T : ℝ) ^ 12 := by
  have hΛ : (1 : ℝ) ≤ Λn n T := Λ_one hn hnT
  have h := Z1_le hn hnT
  have : (1 : ℝ) ≤ (Λn n T : ℝ) ^ 12 := one_le_pow₀ hΛ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold GF
  nlinarith

theorem GF_ge : 4 ≤ GF n T := by
  have h := Z1_nonneg hn hnT
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold GF; linarith

theorem Qp_ge : 2 ≤ Qp n T := by
  have hlc : 0 ≤ Real.log (Fintype.card (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T))) := by
    have : Nonempty (Pool.P0089.Spec (Cp n (NEp n T) (Dp n T)) (Lp n T)) :=
      ⟨(⟨0, Nat.mul_pos (Nat.mul_pos (NEp_pos hn hnT) (Dp_pos (n := n) (T := T))) (NeZero.pos n)⟩, 0,
        ⟨0, Nat.two_pow_pos _⟩)⟩
    exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hR1 : (1 : ℝ) ≤ Rp n T := by exact_mod_cast Rp_ge n T
  have h2 : (1 : ℝ) ≤ 2 * Lp n T + 1 := by have := Nat.cast_nonneg (α := ℝ) (Lp n T); linarith
  have h3 : (1 : ℝ) ≤ Rp n T * (2 * Lp n T + 1) := one_le_mul_of_one_le_of_one_le hR1 h2
  unfold Qp
  nlinarith

theorem sqrt_nT_ge : (n : ℝ) ≤ Real.sqrt (n * T) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnT' : (n : ℝ) ≤ T := by exact_mod_cast hnT
  exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem W_le : Real.sqrt (2 * Qp n T * GF n T * NEp n T) ≤ 65000 * Real.sqrt (n * T) * (Λn n T : ℝ) ^ 8 := by
  have hΛ : (1 : ℝ) ≤ Λn n T := Λ_one hn hnT
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hNE0 : (0 : ℝ) < NEp n T := by exact_mod_cast NEp_pos hn hnT
  have hNE2 : (NEp n T : ℝ) ≤ 2 * T := by exact_mod_cast NEp_le hn hnT
  have hQ := Qp_le hn hnT
  have hG := GF_le hn hnT
  have hG0 : 0 ≤ GF n T := by have := GF_ge hn hnT; linarith
  have hQ0 : 0 ≤ Qp n T := by have := Qp_ge hn hnT; linarith
  have hnT0 : (0 : ℝ) ≤ n * T := by positivity
  have hs2 : Real.sqrt (n * T) ^ 2 = n * T := Real.sq_sqrt hnT0
  have hin : 2 * Qp n T * GF n T * NEp n T ≤ (65000 * Real.sqrt (n * T) * (Λn n T : ℝ) ^ 8) ^ 2 := by
    have hQG : Qp n T * GF n T ≤ 36 * (Λn n T : ℝ) ^ 3 * (29000000 * n * (Λn n T : ℝ) ^ 12) :=
      mul_le_mul hQ hG hG0 (by positivity)
    have e : (65000 * Real.sqrt (n * T) * (Λn n T : ℝ) ^ 8) ^ 2 = 4225000000 * (n * T) * (Λn n T : ℝ) ^ 16 := by
      rw [mul_pow, mul_pow, hs2]; ring
    rw [e]
    have h3 : 2 * Qp n T * GF n T * NEp n T ≤
        2 * (36 * (Λn n T : ℝ) ^ 3 * (29000000 * n * (Λn n T : ℝ) ^ 12)) * (2 * T) := by
      have := mul_le_mul hQG hNE2 hNE0.le (by positivity)
      nlinarith
    have e2 : 2 * (36 * (Λn n T : ℝ) ^ 3 * (29000000 * n * (Λn n T : ℝ) ^ 12)) * (2 * T) =
        4176000000 * (n * T) * (Λn n T : ℝ) ^ 15 := by ring
    have := pow_le_pow_right₀ hΛ (show 15 ≤ 16 by norm_num)
    have : (0 : ℝ) ≤ (Λn n T : ℝ) ^ 15 := by positivity
    nlinarith
  calc Real.sqrt (2 * Qp n T * GF n T * NEp n T) ≤ Real.sqrt ((65000 * Real.sqrt (n * T) * (Λn n T : ℝ) ^ 8) ^ 2) :=
        Real.sqrt_le_sqrt hin
    _ = 65000 * Real.sqrt (n * T) * (Λn n T : ℝ) ^ 8 := Real.sqrt_sq (by positivity)

theorem S2_le : 2 * Real.sqrt (NsF n T * xF n T) ≤ 13000 * (Λn n T : ℝ) ^ 7 := by
  have hΛ : (1 : ℝ) ≤ Λn n T := Λ_one hn hnT
  have hN := NsF_le hn hnT
  have hX0 : 0 ≤ xF n T := by unfold xF; positivity
  have hin : (NsF n T : ℝ) * xF n T ≤ (6500 * (Λn n T : ℝ) ^ 7) ^ 2 := by
    have : (NsF n T : ℝ) * xF n T ≤ 10000000 * (Λn n T : ℝ) ^ 12 * (4 * Λn n T) :=
      mul_le_mul hN (le_of_eq (by unfold xF; rfl)) hX0 (by positivity)
    have e : 10000000 * (Λn n T : ℝ) ^ 12 * (4 * Λn n T) = 40000000 * (Λn n T : ℝ) ^ 13 := by ring
    have := pow_le_pow_right₀ hΛ (show 13 ≤ 14 by norm_num)
    have e2 : (6500 * (Λn n T : ℝ) ^ 7) ^ 2 = 42250000 * (Λn n T : ℝ) ^ 14 := by ring
    nlinarith
  have := Real.sqrt_le_sqrt hin
  rw [Real.sqrt_sq (by positivity)] at this
  linarith

theorem NB_le : (NEp n T : ℝ) / Real.sqrt (Btp n T 0) ≤ 2 * Real.sqrt (n * T) := by
  have hNE0 : (0 : ℝ) < NEp n T := by exact_mod_cast NEp_pos hn hnT
  have hNE2 : (NEp n T : ℝ) ≤ 2 * T := by exact_mod_cast NEp_le hn hnT
  have hB0 : (0 : ℝ) < Btp n T 0 := by rw [Btp_zero]; exact_mod_cast B0_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hnT0 : (0 : ℝ) ≤ n * T := by positivity
  have hNB' := NE_div_B0_le hn hnT
  have hsq : ((NEp n T : ℝ) / Real.sqrt (Btp n T 0)) ^ 2 ≤ (2 * Real.sqrt (n * T)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hB0.le, mul_pow, Real.sq_sqrt hnT0]
    have : (NEp n T : ℝ) ^ 2 / Btp n T 0 = NEp n T * (NEp n T / Btp n T 0) := by ring
    rw [this]
    have := mul_le_mul hNE2 hNB' (by positivity) (by linarith)
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hsq

theorem BZ_le : Real.sqrt (Btp n T 0) * (2 * n * (Dp n T * Lvp n T * Sb n T) + Dp n T * NEp n T * Fbp n T) ≤
    14100000 * Real.sqrt (n * T) * (Λn n T : ℝ) ^ 12 := by
  have hΛ : (1 : ℝ) ≤ Λn n T := Λ_one hn hnT
  have hB0 : (0 : ℝ) < Btp n T 0 := by rw [Btp_zero]; exact_mod_cast B0_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnT' : (n : ℝ) ≤ T := by exact_mod_cast hnT
  have hBn : (Btp n T 0 : ℝ) * n ≤ T := by
    rw [Btp_zero]
    have h := B0_le hn hnT
    have : (B0 n T : ℝ) * n ≤ ((T / n : ℕ) : ℝ) * n := by
      have := (Nat.cast_le (α := ℝ)).2 h; nlinarith
    have h2 : ((T / n : ℕ) : ℝ) * n ≤ T := by exact_mod_cast Nat.div_mul_le_self T n
    linarith
  have hs0 : 0 ≤ Real.sqrt ((n : ℝ) * T) := Real.sqrt_nonneg _
  have hsB : Real.sqrt (Btp n T 0) ≤ Real.sqrt (n * T) := Real.sqrt_le_sqrt (by nlinarith)
  have hsBn : Real.sqrt (Btp n T 0) * n ≤ Real.sqrt (n * T) := by
    have : Real.sqrt (Btp n T 0) * n = Real.sqrt (Btp n T 0 * n ^ 2) := by
      rw [Real.sqrt_mul hB0.le, Real.sqrt_sq (by linarith)]
    rw [this]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hsB0 : 0 ≤ Real.sqrt (Btp n T 0) := Real.sqrt_nonneg _
  have e : Real.sqrt (Btp n T 0) * (2 * n * (Dp n T * Lvp n T * Sb n T) + Dp n T * NEp n T * Fbp n T) =
      2 * (Real.sqrt (Btp n T 0) * n) * (Dp n T * Lvp n T * Sb n T) +
        Real.sqrt (Btp n T 0) * (Dp n T * NEp n T * Fbp n T) := by ring
  rw [e]
  have h1 := DLvSb_le hn hnT
  have h2 := DNEFb_le hn hnT
  have hSb0 : (0 : ℝ) ≤ Sb n T := Nat.cast_nonneg _
  have a1 : 2 * (Real.sqrt (Btp n T 0) * n) * (Dp n T * Lvp n T * Sb n T) ≤
      2 * Real.sqrt (n * T) * (7000000 * (Λn n T : ℝ) ^ 12) :=
    mul_le_mul (by linarith) h1 (by positivity) (by positivity)
  have a2 : Real.sqrt (Btp n T 0) * (Dp n T * NEp n T * Fbp n T) ≤ Real.sqrt (n * T) * (96 * (Λn n T : ℝ) ^ 5) :=
    mul_le_mul hsB h2 (by have := Fbp_nonneg (n := n) (T := T); positivity) hs0
  have := pow_le_pow_right₀ hΛ (show 5 ≤ 12 by norm_num)
  have : Real.sqrt (n * T) * (Λn n T : ℝ) ^ 5 ≤ Real.sqrt (n * T) * (Λn n T : ℝ) ^ 12 :=
    mul_le_mul_of_nonneg_left this hs0
  have : 0 ≤ Real.sqrt (n * T) * (Λn n T : ℝ) ^ 12 := by positivity
  linarith

theorem E1_le : (NEp n T : ℝ) * (Fbp n T + Dp n T * NEp n T * (NEp n T + 1) * Real.exp (-(xF n T))) ≤
    97 * (Λn n T : ℝ) ^ 5 := by
  obtain ⟨hD, -⟩ := params_poly hn hnT
  have hΛ : (1 : ℝ) ≤ Λn n T := Λ_one hn hnT
  have hNE0 : (0 : ℝ) < NEp n T := by exact_mod_cast NEp_pos hn hnT
  have hx := exp_xF_le hn hnT
  have hq : (NEp n T : ℝ) * (NEp n T * (NEp n T + 1)) * (1 / ((NEp n T : ℝ) + 1) ^ 4) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    have h3 : (NEp n T : ℝ) * (NEp n T * (NEp n T + 1)) ≤ ((NEp n T : ℝ) + 1) ^ 3 := by nlinarith
    have h4 : ((NEp n T : ℝ) + 1) ^ 3 ≤ ((NEp n T : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hDe : (Dp n T : ℝ) * ((NEp n T : ℝ) * (NEp n T * (NEp n T + 1)) * Real.exp (-(xF n T))) ≤ Λn n T := by
    have : (NEp n T : ℝ) * (NEp n T * (NEp n T + 1)) * Real.exp (-(xF n T)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hx (by positivity)) hq
    have h0 : 0 ≤ (NEp n T : ℝ) * (NEp n T * (NEp n T + 1)) * Real.exp (-(xF n T)) := by positivity
    have : (0 : ℝ) ≤ Dp n T := Nat.cast_nonneg _
    nlinarith
  have e : (NEp n T : ℝ) * (Fbp n T + Dp n T * NEp n T * (NEp n T + 1) * Real.exp (-(xF n T))) =
      NEp n T * Fbp n T + (Dp n T : ℝ) * ((NEp n T : ℝ) * (NEp n T * (NEp n T + 1)) * Real.exp (-(xF n T))) := by
    ring
  rw [e]
  have := NEFb_le hn hnT
  have := pow_le_pow_right₀ hΛ (show 4 ≤ 5 by norm_num)
  have := pow_le_pow_right₀ hΛ (show 1 ≤ 5 by norm_num)
  simp only [pow_one] at this
  linarith

theorem E2_le : 2 * (NEp n T : ℝ) * Fbp n T ≤ 192 * (Λn n T : ℝ) ^ 5 := by
  have hΛ : (1 : ℝ) ≤ Λn n T := Λ_one hn hnT
  have := NEFb_le hn hnT
  have := pow_le_pow_right₀ hΛ (show 4 ≤ 5 by norm_num)
  nlinarith

/-- **Step B**: the concrete bound at `η = ηF` is `≤ 3·10^16·√(nT)·Λ^27`. -/
theorem FboundF_poly : FboundF n T (ηF n T) ≤ 30000000000000000 * Real.sqrt (n * T) * (Λn n T : ℝ) ^ 27 := by
  have hΛ : (3 : ℝ) ≤ Λn n T := by exact_mod_cast Λn_ge hn hnT
  have hη0 := ηF_pos hn hnT
  have hNE1 : (1 : ℝ) ≤ NEp n T := by exact_mod_cast NEp_pos hn hnT
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ2 := Qp_ge hn hnT
  have hG4 := GF_ge hn hnT
  obtain ⟨hcore, -⟩ := eta_core (Q := Qp n T) (G := GF n T) (NE := NEp n T) (by linarith) (by linarith) hNE1
    (by nlinarith)
  have hA := arithF (n := (n : ℝ)) (s := Real.sqrt (n * T)) (L := (Λn n T : ℝ)) (N := (NsF n T : ℝ)) (X := xF n T)
    (Q := Qp n T) (G := GF n T)
    (Z1 := 2 * n * (Dp n T * Lvp n T * Sb n T) + Dp n T * NEp n T * Fbp n T)
    (S2 := 2 * Real.sqrt (NsF n T * xF n T)) (V := Qp n T / ηF n T * GF n T + ηF n T / 2 * NEp n T)
    (W := Real.sqrt (2 * Qp n T * GF n T * NEp n T)) (NB := (NEp n T : ℝ) / Real.sqrt (Btp n T 0))
    (BZ := Real.sqrt (Btp n T 0) * (2 * n * (Dp n T * Lvp n T * Sb n T) + Dp n T * NEp n T * Fbp n T))
    (E1 := (NEp n T : ℝ) * (Fbp n T + Dp n T * NEp n T * (NEp n T + 1) * Real.exp (-(xF n T))))
    (E2 := 2 * (NEp n T : ℝ) * Fbp n T)
    (by linarith) (sqrt_nT_ge hn hnT) hΛ (Nat.cast_nonneg _) (NsF_le hn hnT) (by unfold xF; positivity)
    (by unfold xF; linarith) (by linarith) (GF_le hn hnT) (by linarith) (Qp_le hn hnT) hcore (W_le hn hnT)
    (by positivity) (S2_le hn hnT) (NB_le hn hnT) (BZ_le hn hnT) (Z1_le hn hnT) (E1_le hn hnT) (E2_le hn hnT)
  have h1 := FboundF_le hn hnT hη0
  refine h1.trans (le_of_eq_of_le ?_ hA)
  unfold GF
  ring

omit hn hnT in
theorem ηF_le_one : ηF n T ≤ 1 := min_le_left _ _

end StepC

end StepB

end Pool.P0147.Par
