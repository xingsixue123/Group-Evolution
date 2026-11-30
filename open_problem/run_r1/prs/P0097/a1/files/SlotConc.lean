import Pool.P0088.SlotProcess
import Pool.P0097.AdaptedTail
import Pool.P0097.CoverClose

/-!
# Concentration of the slot estimates of P0088's one-free-query process

For P0088's process (`runO`), with losses in `[0, 1]`, `S ≥ 1` slots and slot draws uniform and independent:

* `Xerr`: the per-round error increment of a copy's estimate over an epoch window. It is adapted, with conditional
  mean `0` (`mean_Xerr`, from P0088's `mean_round`), conditional second moment `≤ S` (`sq_Xerr`) and range `≤ S`
  (`abs_Xerr`).
* `adSum_Xerr`: its adapted sum is the estimation error `errE` = (estimate over the window) − (true loss over the
  epochs of the window in which the copy occupies a slot, `trueOn`).
* `tail_estimate` (`0 ≤ z ≤ 2(e₂−e₁)B`): `P(|err| ≥ z) ≤ 2 exp(−z²/(4S(e₂−e₁)B))`; `tail_err` (all `z ≥ 0`, uniform
  in the window): `≤ 2 exp(−min(z²/(4SAB), z/(2S)))`.
* `prob_bad_le`: union bound over all copies and windows `e₁ < e₂ ≤ A`.
* `covered_true_of_good`: on the good event, estimated chain covers are chain covers under the true losses `Ctrue`,
  with margin widened by `(len + 1)·z`.
* `trueOn_eq_of_present`: on epochs where the copy is a pool member and the pool fits in the slots, `trueOn` is the
  copy's true loss.
-/

open Finset Real Pool.P0052 Pool.P0088

namespace Pool.P0097

variable {ι : Type*} [LinearOrder ι] (E : ι → ℕ) (θ : ℝ) (R : ℕ) [Fintype ι] (K : ℕ) {n : ℕ}
  (arm : ι → Fin n) (ℓ : ℕ → Fin n → ℝ) (B S : ℕ) (lev : ℕ → ℕ) (ord : Finset ι → List ι)
  (ωs : ι → Bool) (φ : ℕ → ℕ → Fin K → ι → Bool)

/-- The observation list at round `u`, computed from the slot draws `p` of the earlier rounds. -/
noncomputable def Lst (u : ℕ) (p : Fin u → Fin S) : List ι :=
  obs S ord (members (startOf E ωs (runO E θ R K arm ℓ B S lev ord ωs φ (ext S p) (u / B)) (u / B)))

/-- The observation list of epoch `a` in the run on draws `y`. -/
noncomputable def Lep (y : ℕ → ℕ) (a : ℕ) : List ι :=
  obs S ord (members (startOf E ωs (runO E θ R K arm ℓ B S lev ord ωs φ y a) a))

/-- The error increment of copy `x`'s estimate at round `u`, for the epoch window `[e₁, e₂)`. -/
noncomputable def Xerr (x : ι) (e₁ e₂ : ℕ) (u : ℕ) (p : Fin u → Fin S) (k : Fin S) : ℝ :=
  if e₁ * B ≤ u ∧ u < e₂ * B then
    (if (Lst E θ R K arm ℓ B S lev ord ωs φ u p)[(k : ℕ)]? = some x then (S : ℝ) * ℓ u (arm x) else 0) -
      (if x ∈ Lst E θ R K arm ℓ B S lev ord ωs φ u p then ℓ u (arm x) else 0)
  else 0

/-- The true loss of `x` over the epochs of `[e₁, e₂)` in which `x` occupies a slot. -/
noncomputable def trueOn (y : ℕ → ℕ) (x : ι) (e₁ e₂ : ℕ) : ℝ :=
  ∑ a ∈ Ico e₁ e₂, if x ∈ Lep E θ R K arm ℓ B S lev ord ωs φ y a then ∑ r ∈ range B, ℓ (a * B + r) (arm x) else 0


/-- Slot orders that list each pool member exactly once. -/
def GoodOrd (ord : Finset ι → List ι) : Prop :=
  ∀ Q, (ord Q).Nodup ∧ (ord Q).length = Q.card ∧ ∀ x, x ∈ ord Q ↔ x ∈ Q

theorem goodOrd_plain : GoodOrd (ordPlain (ι := ι)) :=
  fun Q => ⟨ordPlain_nodup Q, length_ordPlain Q, mem_ordPlain Q⟩

theorem goodOrd_last (c : ι) : GoodOrd (ordLast c) :=
  fun Q => ⟨ordLast_nodup c Q, length_ordLast c Q, mem_ordLast c Q⟩

theorem obs_nodup {ord : Finset ι → List ι} (hord : GoodOrd ord) (Q : Finset ι) : (obs S ord Q).Nodup := by
  unfold obs; split_ifs; exacts [(hord Q).1, List.nodup_nil]

theorem obs_length {ord : Finset ι → List ι} (hord : GoodOrd ord) (Q : Finset ι) : (obs S ord Q).length ≤ S := by
  unfold obs; split_ifs with h; · rw [(hord Q).2.1]; exact h
  · simp

variable {E θ R K arm ℓ B S lev ord ωs φ}

/-- Centered one-round increment: mean `0`. -/
theorem mean_centered (L : List ι) (hL : L.Nodup) (hLS : L.length ≤ S) (x : ι) (v : ℝ) :
    ∑ k : Fin S, (1 / (S : ℝ)) * ((if L[(k : ℕ)]? = some x then (S : ℝ) * v else 0) -
      (if x ∈ L then v else 0)) = 0 := by
  classical
  have hm := mean_round S L hL hLS x v
  have h2 : ∑ k : Fin S, (1 / (S : ℝ)) * (if x ∈ L then v else 0) = if x ∈ L then v else 0 := by
    by_cases hx : x ∈ L
    · have hS : (S : ℝ) ≠ 0 := by
        have := (List.length_pos_of_mem hx).trans_le hLS
        exact_mod_cast this.ne'
      simp only [hx, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · simp [hx]
  simp only [mul_sub, Finset.sum_sub_distrib, hm, h2, sub_self]

/-- Centered one-round increment: second moment `≤ S · v²`. -/
theorem sq_centered (L : List ι) (hL : L.Nodup) (hLS : L.length ≤ S) (x : ι) (v : ℝ) :
    ∑ k : Fin S, (1 / (S : ℝ)) * ((if L[(k : ℕ)]? = some x then (S : ℝ) * v else 0) -
      (if x ∈ L then v else 0)) ^ 2 ≤ S * v ^ 2 := by
  classical
  by_cases hx : x ∈ L
  · have hS1 : (1 : ℝ) ≤ S := by
      have := (List.length_pos_of_mem hx).trans_le hLS
      exact_mod_cast this
    have hS : (S : ℝ) ≠ 0 := by linarith
    have hY := mean_round S L hL hLS x v
    have hY2 := mean_round S L hL hLS x ((S : ℝ) * v ^ 2)
    simp only [hx, if_true] at hY hY2 ⊢
    have hexp : ∀ k : Fin S, (1 / (S : ℝ)) * ((if L[(k : ℕ)]? = some x then (S : ℝ) * v else 0) - v) ^ 2 =
        (1 / (S : ℝ)) * (if L[(k : ℕ)]? = some x then (S : ℝ) * ((S : ℝ) * v ^ 2) else 0) -
          2 * v * ((1 / (S : ℝ)) * (if L[(k : ℕ)]? = some x then (S : ℝ) * v else 0)) +
          v ^ 2 * (1 / (S : ℝ)) := by
      intro k; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => hexp k, Finset.sum_add_distrib, Finset.sum_sub_distrib, hY2,
      ← Finset.mul_sum, hY, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    nlinarith [sq_nonneg v]
  · simp only [hx, if_false, sub_zero]
    have : ∀ k : Fin S, L[(k : ℕ)]? ≠ some x := fun k h => hx (List.mem_of_getElem? h)
    simp only [this, if_false]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero]
    positivity

/-- Conditional mean `0`. -/
theorem mean_Xerr (hord : GoodOrd ord) (x : ι) (e₁ e₂ u : ℕ) (p : Fin u → Fin S) :
    ∑ k : Fin S, (1 / (S : ℝ)) * Xerr E θ R K arm ℓ B S lev ord ωs φ x e₁ e₂ u p k = 0 := by
  by_cases hw : e₁ * B ≤ u ∧ u < e₂ * B
  · simp only [Xerr, if_pos hw]
    exact mean_centered _ (obs_nodup S hord _) (obs_length S hord _) x _
  · simp [Xerr, if_neg hw]

/-- Conditional second moment `≤ S` on the window, for losses in `[0, 1]`. -/
theorem sq_Xerr (hord : GoodOrd ord) (hℓ : ∀ u i, 0 ≤ ℓ u i ∧ ℓ u i ≤ 1) (x : ι) (e₁ e₂ u : ℕ)
    (p : Fin u → Fin S) :
    ∑ k : Fin S, (1 / (S : ℝ)) * Xerr E θ R K arm ℓ B S lev ord ωs φ x e₁ e₂ u p k ^ 2 ≤
      if e₁ * B ≤ u ∧ u < e₂ * B then (S : ℝ) else 0 := by
  by_cases hw : e₁ * B ≤ u ∧ u < e₂ * B
  · simp only [Xerr, if_pos hw]
    refine (sq_centered _ (obs_nodup S hord _) (obs_length S hord _) x _).trans ?_
    have hv0 := (hℓ u (arm x)).1
    have hv1 := (hℓ u (arm x)).2
    have : ℓ u (arm x) ^ 2 ≤ 1 := by nlinarith
    nlinarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
  · simp [Xerr, if_neg hw]

/-- Values in `[-S, S]` for losses in `[0, 1]` and `S ≥ 1`. -/
theorem abs_Xerr (hℓ : ∀ u i, 0 ≤ ℓ u i ∧ ℓ u i ≤ 1) (hS : 1 ≤ S) (x : ι) (e₁ e₂ u : ℕ)
    (p : Fin u → Fin S) (k : Fin S) :
    |Xerr E θ R K arm ℓ B S lev ord ωs φ x e₁ e₂ u p k| ≤ S := by
  have hv0 := (hℓ u (arm x)).1
  have hv1 := (hℓ u (arm x)).2
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  unfold Xerr
  split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith


/-! ### The adapted sum is the estimation error -/

variable (E θ R K arm ℓ B S lev ord ωs φ)

theorem sum_range_mul_eq (g : ℕ → ℝ) : ∀ e, ∑ u ∈ range (e * B), g u = ∑ a ∈ range e, ∑ r ∈ range B, g (a * B + r)
  | 0 => by simp
  | e + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_eq g e, Finset.sum_range_succ]

theorem Cfin_succ (y : ℕ → ℕ) (x : ι) (a : ℕ) :
    Cfin E θ R K arm ℓ B S lev ord ωs φ y x (a + 1) =
      Cfin E θ R K arm ℓ B S lev ord ωs φ y x a + epochEst arm ℓ B S (Lep E θ R K arm ℓ B S lev ord ωs φ y a) y a x := by
  simp only [Cfin, runO, Lep, startOf]
  rw [if_neg (by omega)]

theorem Cfin_zero (y : ℕ → ℕ) (x : ι) : Cfin E θ R K arm ℓ B S lev ord ωs φ y x 0 = 0 := rfl

theorem Cfin_eq_sum (y : ℕ → ℕ) (x : ι) : ∀ e,
    Cfin E θ R K arm ℓ B S lev ord ωs φ y x e =
      ∑ a ∈ range e, epochEst arm ℓ B S (Lep E θ R K arm ℓ B S lev ord ωs φ y a) y a x
  | 0 => by simp [Cfin_zero]
  | e + 1 => by rw [Cfin_succ, Cfin_eq_sum y x e, Finset.sum_range_succ]

/-- The observation list computed from a prefix is the actual one. -/
theorem Lst_pre {T : ℕ} (ω : Fin T → Fin S) (u : ℕ) (hu : u ≤ T) :
    Lst E θ R K arm ℓ B S lev ord ωs φ u (Pool.P0097.pre ω u hu) =
      Lep E θ R K arm ℓ B S lev ord ωs φ (ext S ω) (u / B) := by
  unfold Lst Lep
  congr 3
  apply runO_ylocal
  intro v hv
  have hvu : v < u := lt_of_lt_of_le hv (Nat.div_mul_le_self u B)
  have hvT : v < T := lt_of_lt_of_le hvu hu
  simp [Pool.P0088.ext, Pool.P0097.pre, hvu, hvT]

/-- The round increment without the window. -/
noncomputable def Ginc {T : ℕ} (ω : Fin T → Fin S) (x : ι) (u : ℕ) : ℝ :=
  (if (Lep E θ R K arm ℓ B S lev ord ωs φ (ext S ω) (u / B))[ext S ω u]? = some x then (S : ℝ) * ℓ u (arm x)
    else 0) - (if x ∈ Lep E θ R K arm ℓ B S lev ord ωs φ (ext S ω) (u / B) then ℓ u (arm x) else 0)

theorem sum_Ginc_epochs {T : ℕ} (ω : Fin T → Fin S) (x : ι) (hB : 0 < B) (e : ℕ) :
    ∑ u ∈ range (e * B), Ginc E θ R K arm ℓ B S lev ord ωs φ ω x u =
      Cfin E θ R K arm ℓ B S lev ord ωs φ (ext S ω) x e - trueOn E θ R K arm ℓ B S lev ord ωs φ (ext S ω) x 0 e := by
  rw [sum_range_mul_eq, Cfin_eq_sum, trueOn, ← Finset.range_eq_Ico, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdiv : ∀ r ∈ range B, (a * B + r) / B = a := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hr, zero_add]
  unfold Ginc epochEst
  rw [Finset.sum_congr rfl fun r hr => by rw [hdiv r hr], Finset.sum_sub_distrib]
  congr 1
  by_cases hx : x ∈ Lep E θ R K arm ℓ B S lev ord ωs φ (ext S ω) a
  · simp [hx]
  · simp [hx]

/-- **Identity.** The adapted sum of the error increments over the window `[e₁, e₂)` is the estimation error of
`x` over that window: estimate minus true loss over the epochs in which `x` occupies a slot. -/
theorem adSum_Xerr {T : ℕ} (ω : Fin T → Fin S) (x : ι) (e₁ e₂ : ℕ) (h12 : e₁ ≤ e₂) (hT : e₂ * B ≤ T)
    (hB : 0 < B) :
    Pool.P0097.adSum (Xerr E θ R K arm ℓ B S lev ord ωs φ x e₁ e₂) T ω =
      (Cfin E θ R K arm ℓ B S lev ord ωs φ (ext S ω) x e₂ - Cfin E θ R K arm ℓ B S lev ord ωs φ (ext S ω) x e₁) -
        trueOn E θ R K arm ℓ B S lev ord ωs φ (ext S ω) x e₁ e₂ := by
  classical
  rw [Pool.P0097.adSum_eq_sum]
  have hterm : ∀ u : Fin T, Xerr E θ R K arm ℓ B S lev ord ωs φ x e₁ e₂ u (Pool.P0097.pre ω u u.2.le) (ω u) =
      if e₁ * B ≤ (u : ℕ) ∧ (u : ℕ) < e₂ * B then Ginc E θ R K arm ℓ B S lev ord ωs φ ω x u else 0 := by
    intro u
    unfold Xerr Ginc
    rw [Lst_pre]
    have : Pool.P0088.ext S ω u = (ω u : ℕ) := by simp [Pool.P0088.ext, u.2]
    rw [this]
  rw [Finset.sum_congr rfl fun u _ => hterm u]
  rw [Fin.sum_univ_eq_sum_range (fun u => if e₁ * B ≤ u ∧ u < e₂ * B then
    Ginc E θ R K arm ℓ B S lev ord ωs φ ω x u else 0)]
  rw [← Finset.sum_filter]
  have hfilt : (range T).filter (fun u => e₁ * B ≤ u ∧ u < e₂ * B) = Ico (e₁ * B) (e₂ * B) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_right B h12), sum_Ginc_epochs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB,
    sum_Ginc_epochs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB]
  have htr : trueOn E θ R K arm ℓ B S lev ord ωs φ (ext S ω) x 0 e₂ =
      trueOn E θ R K arm ℓ B S lev ord ωs φ (ext S ω) x 0 e₁ +
        trueOn E θ R K arm ℓ B S lev ord ωs φ (ext S ω) x e₁ e₂ := by
    unfold trueOn
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le e₁) h12]
  rw [htr]; ring


/-- **Concentration of the slot estimates.** For losses in `[0, 1]`, `S ≥ 1` slots, uniform slot draws over
`A` epochs, a copy `x` and an epoch window `[e₁, e₂)` with `e₁ < e₂ ≤ A`: for `0 ≤ z ≤ 2(e₂ − e₁)B`, the probability
that the estimation error of `x` over the window is at least `z` in absolute value is at most
`2 exp(−z²/(4 S (e₂ − e₁) B))`. -/
theorem tail_estimate (hord : GoodOrd ord) (hℓ : ∀ u i, 0 ≤ ℓ u i ∧ ℓ u i ≤ 1) (hS : 1 ≤ S) (hB : 0 < B)
    (x : ι) (e₁ e₂ A : ℕ) (h12 : e₁ < e₂) (hA : e₂ ≤ A) (z : ℝ) (hz0 : 0 ≤ z)
    (hz : z ≤ 2 * ((e₂ - e₁ : ℕ) * B : ℝ)) :
    ∑ ω : Fin (A * B) → Fin S, Pool.P0070.wR (fun _ => (1 : ℝ) / S) ω *
        (if z ≤ |(Cfin E θ R K arm ℓ B S lev ord ωs φ (Pool.P0088.ext S ω) x e₂ -
            Cfin E θ R K arm ℓ B S lev ord ωs φ (Pool.P0088.ext S ω) x e₁) -
            trueOn E θ R K arm ℓ B S lev ord ωs φ (Pool.P0088.ext S ω) x e₁ e₂| then 1 else 0) ≤
      2 * exp (-(z ^ 2 / (4 * ((S : ℝ) * ((e₂ - e₁ : ℕ) * B : ℝ))))) := by
  classical
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hSpos : (0 : ℝ) < S := by linarith
  have hT : e₂ * B ≤ A * B := Nat.mul_le_mul_right B hA
  have hlen : (0 : ℝ) < ((e₂ - e₁ : ℕ) * B : ℝ) := by
    have : 0 < e₂ - e₁ := by omega
    positivity
  have hμ1 : ∑ _y : Fin S, (1 : ℝ) / S = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hb : ∑ u ∈ range (A * B), (if e₁ * B ≤ u ∧ u < e₂ * B then (S : ℝ) else 0) ≤
      (S : ℝ) * ((e₂ - e₁ : ℕ) * B : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (range (A * B)).filter (fun u => e₁ * B ≤ u ∧ u < e₂ * B) = Ico (e₁ * B) (e₂ * B) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt, Nat.card_Ico, ← Nat.sub_mul]
    push_cast
    rw [mul_comm]
  have h := Pool.P0097.tail_abs_adSum (fun _ => (1 : ℝ) / S) (fun _ => by positivity) hμ1
    (Xerr E θ R K arm ℓ B S lev ord ωs φ x e₁ e₂) (fun u => if e₁ * B ≤ u ∧ u < e₂ * B then (S : ℝ) else 0)
    hSpos (mul_pos hSpos hlen) (fun u p => mean_Xerr hord x e₁ e₂ u p)
    (fun u p => sq_Xerr hord hℓ x e₁ e₂ u p) (fun u p k => abs_Xerr hℓ hS x e₁ e₂ u p k) (A * B) hb hz0
    (by rw [mul_div_assoc, mul_div_cancel_left₀ _ hSpos.ne']; exact hz)
  simp_rw [adSum_Xerr E θ R K arm ℓ B S lev ord ωs φ _ x e₁ e₂ h12.le hT hB] at h
  exact h


/-- The estimation error of `x` over the epoch window `[e₁, e₂)` on slot draws `ω`. -/
noncomputable def errE {T : ℕ} (ω : Fin T → Fin S) (x : ι) (e₁ e₂ : ℕ) : ℝ :=
  (Cfin E θ R K arm ℓ B S lev ord ωs φ (Pool.P0088.ext S ω) x e₂ -
    Cfin E θ R K arm ℓ B S lev ord ωs φ (Pool.P0088.ext S ω) x e₁) -
    trueOn E θ R K arm ℓ B S lev ord ωs φ (Pool.P0088.ext S ω) x e₁ e₂

/-- Concentration for every deviation `z ≥ 0` (Bernstein form), for a window `[e₁, e₂)` with `e₂ ≤ A`. -/
theorem tail_err (hord : GoodOrd ord) (hℓ : ∀ u i, 0 ≤ ℓ u i ∧ ℓ u i ≤ 1) (hS : 1 ≤ S) (hB : 0 < B)
    (x : ι) (e₁ e₂ A : ℕ) (h12 : e₁ < e₂) (hA : e₂ ≤ A) (z : ℝ) (hz0 : 0 ≤ z) :
    ∑ ω : Fin (A * B) → Fin S, Pool.P0070.wR (fun _ => (1 : ℝ) / S) ω *
        (if z ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂| then 1 else 0) ≤
      2 * exp (-(min (z ^ 2 / (4 * ((S : ℝ) * (((e₂ - e₁) * B : ℕ) : ℝ)))) (z / (2 * S)))) := by
  classical
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hSpos : (0 : ℝ) < S := by linarith
  have hT : e₂ * B ≤ A * B := Nat.mul_le_mul_right B hA
  have hlenN : (e₂ - e₁) * B ≤ A * B := Nat.mul_le_mul_right B (by omega)
  have hlen : (0 : ℝ) < ((e₂ - e₁ : ℕ) * B : ℝ) := by
    have : 0 < e₂ - e₁ := by omega
    positivity
  have hμ1 : ∑ _y : Fin S, (1 : ℝ) / S = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hb : ∑ u ∈ range (A * B), (if e₁ * B ≤ u ∧ u < e₂ * B then (S : ℝ) else 0) ≤
      (S : ℝ) * ((e₂ - e₁ : ℕ) * B : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (range (A * B)).filter (fun u => e₁ * B ≤ u ∧ u < e₂ * B) = Ico (e₁ * B) (e₂ * B) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt, Nat.card_Ico, ← Nat.sub_mul]
    push_cast
    rw [mul_comm]
  have h := Pool.P0097.tail_abs_adSum_all (fun _ => (1 : ℝ) / S) (fun _ => by positivity) hμ1
    (Xerr E θ R K arm ℓ B S lev ord ωs φ x e₁ e₂) (fun u => if e₁ * B ≤ u ∧ u < e₂ * B then (S : ℝ) else 0)
    hSpos (mul_pos hSpos hlen) (fun u p => mean_Xerr hord x e₁ e₂ u p)
    (fun u p => sq_Xerr hord hℓ x e₁ e₂ u p) (fun u p k => abs_Xerr hℓ hS x e₁ e₂ u p k) (A * B) hb hz0
  simp_rw [adSum_Xerr E θ R K arm ℓ B S lev ord ωs φ _ x e₁ e₂ h12.le hT hB] at h
  have hc : (((e₂ - e₁) * B : ℕ) : ℝ) = ((e₂ - e₁ : ℕ) * B : ℝ) := by push_cast; ring
  rw [hc]; exact h

/-- An indicator of an existential over a finite index set is at most the sum of the indicators. -/
theorem ind_exists_le {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] [Decidable (∃ a ∈ s, P a)] :
    (if ∃ a ∈ s, P a then (1 : ℝ) else 0) ≤ ∑ a ∈ s, if P a then 1 else 0 := by
  split_ifs with h
  · obtain ⟨a, ha, hP⟩ := h
    calc (1 : ℝ) = if P a then 1 else 0 := by rw [if_pos hP]
      _ ≤ ∑ a ∈ s, if P a then 1 else 0 :=
        Finset.single_le_sum (f := fun a => if P a then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) ha
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

open Classical in
/-- **The good estimation event, by a union bound.** Let `z : ℕ → ℝ` be a width depending on the window length (in
epochs), with Bernstein exponent at least `L` for every length: `min(z d²/(4S·dB), z d/(2S)) ≥ L` for `d ≥ 1`. Then the
probability that some copy has, on some window `[e₁, e₂)` with `e₁ < e₂ ≤ A`, an estimation error of absolute value
`≥ z (e₂ − e₁)` is at most `|ι| · (A+1)² · 2e^{−L}`. For example `z d = max(√(4S·dB·L), 2S·L)`. -/
theorem prob_bad_le (hord : GoodOrd ord) (hℓ : ∀ u i, 0 ≤ ℓ u i ∧ ℓ u i ≤ 1) (hS : 1 ≤ S) (hB : 0 < B)
    (A : ℕ) (z : ℕ → ℝ) (hz0 : ∀ d, 0 ≤ z d) (Lx : ℝ)
    (hL : ∀ d, 1 ≤ d → Lx ≤ min (z d ^ 2 / (4 * ((S : ℝ) * ((d * B : ℕ) : ℝ)))) (z d / (2 * S))) :
    ∑ ω : Fin (A * B) → Fin S, Pool.P0070.wR (fun _ => (1 : ℝ) / S) ω *
        (if ∃ x ∈ (Finset.univ : Finset ι), ∃ e₁ ∈ range (A + 1), ∃ e₂ ∈ range (A + 1),
            e₁ < e₂ ∧ z (e₂ - e₁) ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂| then 1 else 0) ≤
      (Fintype.card ι : ℝ) * (A + 1) ^ 2 * (2 * exp (-Lx)) := by
  classical
  set bnd := 2 * exp (-Lx)
  have hw0 : ∀ ω : Fin (A * B) → Fin S, 0 ≤ Pool.P0070.wR (fun _ => (1 : ℝ) / S) ω :=
    Pool.P0097.wR_nonneg _ (fun _ => by positivity)
  calc ∑ ω : Fin (A * B) → Fin S, Pool.P0070.wR (fun _ => (1 : ℝ) / S) ω *
        (if ∃ x ∈ (Finset.univ : Finset ι), ∃ e₁ ∈ range (A + 1), ∃ e₂ ∈ range (A + 1),
            e₁ < e₂ ∧ z (e₂ - e₁) ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂| then 1 else 0)
      ≤ ∑ ω : Fin (A * B) → Fin S, Pool.P0070.wR (fun _ => (1 : ℝ) / S) ω *
          ∑ x : ι, ∑ e₁ ∈ range (A + 1), ∑ e₂ ∈ range (A + 1),
            (if e₁ < e₂ ∧ z (e₂ - e₁) ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂| then 1 else 0) := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw0 ω)
        have hnn : ∀ x : ι, ∀ e₁ e₂ : ℕ, (0 : ℝ) ≤
            if e₁ < e₂ ∧ z (e₂ - e₁) ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂| then 1 else 0 :=
          fun _ _ _ => by split_ifs <;> norm_num
        by_cases h : ∃ x ∈ (Finset.univ : Finset ι), ∃ e₁ ∈ range (A + 1), ∃ e₂ ∈ range (A + 1),
            e₁ < e₂ ∧ z (e₂ - e₁) ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂|
        · rw [if_pos h]
          obtain ⟨x, hx, e₁, he₁, e₂, he₂, hP⟩ := h
          calc (1 : ℝ) = if e₁ < e₂ ∧ z (e₂ - e₁) ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂| then 1 else 0 := by
                rw [if_pos hP]
            _ ≤ ∑ e₂' ∈ range (A + 1),
                (if e₁ < e₂' ∧ z (e₂' - e₁) ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂'| then 1 else 0) :=
                Finset.single_le_sum (f := fun e₂' => _) (fun e _ => hnn x e₁ e) he₂
            _ ≤ ∑ e₁' ∈ range (A + 1), ∑ e₂' ∈ range (A + 1),
                (if e₁' < e₂' ∧ z (e₂' - e₁') ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁' e₂'| then 1 else 0) :=
                Finset.single_le_sum (f := fun e₁' => ∑ e₂' ∈ range (A + 1), _)
                  (fun e _ => Finset.sum_nonneg fun e' _ => hnn x e e') he₁
            _ ≤ _ := Finset.single_le_sum (f := fun x' => ∑ e₁' ∈ range (A + 1), ∑ e₂' ∈ range (A + 1), _)
                  (fun x' _ => Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun e' _ => hnn x' e e') hx
        · rw [if_neg h]
          exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun e' _ => hnn x e e'
    _ = ∑ x : ι, ∑ e₁ ∈ range (A + 1), ∑ e₂ ∈ range (A + 1), ∑ ω : Fin (A * B) → Fin S,
          Pool.P0070.wR (fun _ => (1 : ℝ) / S) ω *
            (if e₁ < e₂ ∧ z (e₂ - e₁) ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂| then 1 else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ _x : ι, ∑ _e₁ ∈ range (A + 1), ∑ _e₂ ∈ range (A + 1), bnd := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e₁ _ => Finset.sum_le_sum fun e₂ he₂ => ?_
        by_cases h12 : e₁ < e₂
        · have hA : e₂ ≤ A := by rw [Finset.mem_range] at he₂; omega
          refine le_trans (Finset.sum_le_sum fun ω _ => ?_) ((tail_err E θ R K arm ℓ B S lev ord ωs φ hord hℓ hS hB
            x e₁ e₂ A h12 hA (z (e₂ - e₁)) (hz0 _)).trans ?_)
          · refine mul_le_mul_of_nonneg_left ?_ (hw0 ω)
            by_cases hz : z (e₂ - e₁) ≤ |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂|
            · rw [if_pos ⟨h12, hz⟩, if_pos hz]
            · rw [if_neg (fun h => hz h.2), if_neg hz]
          · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg (hL (e₂ - e₁) (by omega))))
              (by norm_num)
        · simp only [h12, false_and, if_false, mul_zero, Finset.sum_const_zero]
          positivity
    _ = (Fintype.card ι : ℝ) * (A + 1) ^ 2 * bnd := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
        push_cast; ring

/-! ### Estimated covers are true covers on the good event -/

/-- The true cumulative loss of `x` over the epochs before `e` in which it occupied a slot. -/
noncomputable def Ctrue {T : ℕ} (ω : Fin T → Fin S) (x : ι) (e : ℕ) : ℝ :=
  trueOn E θ R K arm ℓ B S lev ord ωs φ (Pool.P0088.ext S ω) x 0 e

theorem Lint_err {T : ℕ} (ω : Fin T → Fin S) (x : ι) (e₁ e₂ : ℕ) (h12 : e₁ ≤ e₂) :
    Pool.P0030.Lint (Cfin E θ R K arm ℓ B S lev ord ωs φ (Pool.P0088.ext S ω)) x e₁ e₂ -
      Pool.P0030.Lint (Ctrue E θ R K arm ℓ B S lev ord ωs φ ω) x e₁ e₂ =
      errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂ := by
  unfold Pool.P0030.Lint Ctrue errE trueOn
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le e₁) h12]
  ring

/-- **Estimated covers are true covers on the good event.** Let `z : ℕ → ℝ` be a nondecreasing nonnegative width
(in the window length). If every estimation error over a window `[e₁, e₂)` with `e₂ ≤ A` is smaller than `z (e₂ − e₁)`,
then for a merge time `t ≤ A`, a chain cover of `j` with margin `θ'` under the estimates is a chain cover with margin
`θ' + (len + 1)·z (t − E j)` under the true losses `Ctrue`. So the widening scales with `j`'s lifespan, not with `A`. -/
theorem covered_true_of_good {T : ℕ} (ω : Fin T → Fin S) {z : ℕ → ℝ} (hz : ∀ d, 0 ≤ z d) (hmono : Monotone z)
    {θ' : ℝ} {A t len : ℕ} (htA : t ≤ A)
    (hgood : ∀ x e₁ e₂, e₁ < e₂ → e₂ ≤ A → |errE E θ R K arm ℓ B S lev ord ωs φ ω x e₁ e₂| < z (e₂ - e₁))
    {F : Finset ι} {j : ι}
    (hc : Pool.P0030.Covered E (Cfin E θ R K arm ℓ B S lev ord ωs φ (Pool.P0088.ext S ω)) t θ' F j len) :
    Pool.P0030.Covered E (Ctrue E θ R K arm ℓ B S lev ord ωs φ ω) t (θ' + (len + 1) * z (t - E j)) F j len := by
  have hclose : ∀ G : Finset ι, Pool.P0097.Close E (Cfin E θ R K arm ℓ B S lev ord ωs φ (Pool.P0088.ext S ω))
      (Ctrue E θ R K arm ℓ B S lev ord ωs φ ω) G (z (t - E j)) (E j) t := by
    intro G f _ e₁ e₂ _ hlo h12 h2t
    rw [Lint_err E θ R K arm ℓ B S lev ord ωs φ ω f e₁ e₂ h12]
    rcases h12.lt_or_eq with h | h
    · exact (hgood f e₁ e₂ h (h2t.trans htA)).le.trans (hmono (by omega))
    · subst h; simp [errE, trueOn, hz]
  exact Pool.P0097.covered_of_close E t (hz _) (hclose F) (hclose {j}) hc

/-- On epochs in which `x` is a pool member and the pool fits in the slots, `trueOn` is `x`'s true loss. -/
theorem trueOn_eq_of_present (hord : GoodOrd ord) (y : ℕ → ℕ) (x : ι) (e₁ e₂ : ℕ)
    (hpres : ∀ a ∈ Ico e₁ e₂, x ∈ members (startOf E ωs (runO E θ R K arm ℓ B S lev ord ωs φ y a) a) ∧
      (members (startOf E ωs (runO E θ R K arm ℓ B S lev ord ωs φ y a) a)).card ≤ S) :
    trueOn E θ R K arm ℓ B S lev ord ωs φ y x e₁ e₂ = ∑ a ∈ Ico e₁ e₂, ∑ r ∈ range B, ℓ (a * B + r) (arm x) := by
  unfold trueOn
  refine Finset.sum_congr rfl fun a ha => ?_
  have hmem : x ∈ Lep E θ R K arm ℓ B S lev ord ωs φ y a := by
    unfold Lep obs
    rw [if_pos (hpres a ha).2]
    exact ((hord _).2.2 x).2 (hpres a ha).1
  rw [if_pos hmem]

end Pool.P0097
