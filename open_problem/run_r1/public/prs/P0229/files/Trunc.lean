import Pool.P0186.RunMix

/-!
# Horizon truncation for P0186's per-run hypotheses

P0186's `ActHyp` asks its learner/IX/tail inequalities on EVERY interval `[s, s')` of ℕ, while the merged inputs
(P0208, P0212, P0216, P0220, P0224, …) hold on intervals inside `[0, T)` only. Truncating every sequence to
`[0, T)` (zero afterwards) turns the horizon-restricted inequalities into P0186's unrestricted ones, and the walk
bound over `range T` is unchanged.

Not every hypothesis is restricted to the horizon. Two PROCESS facts about the (untruncated) actual run are still
needed at EVERY round: `hinc` (the actual run's data increments are nonnegative at rounds `u ≥ T`) and
`ActHypT.haux` (the retirement set `aux` is monotone at every round). Both are natural for P0156-type runs (slot
estimates and the fake `+1` data are nonnegative; retirement is permanent), but an instance must check them for all
rounds, not only inside `[0, T)`.
-/

namespace Pool.P0229

open Finset Pool.P0156 Pool.P0186 Pool.P0105 Pool.P0065 Pool.P0135

/-- Truncation of a real sequence to `[0, T)`. -/
def tr (T : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := fun u => if u < T then f u else 0

/-- Truncation of an indexed real sequence to `[0, T)`. -/
def trI {κ : Type*} (T : ℕ) (f : ℕ → κ → ℝ) : ℕ → κ → ℝ := fun u x => if u < T then f u x else 0

lemma filter_Ico_lt (T s s' : ℕ) : (Ico s s').filter (· < T) = Ico s (min s' T) := by
  ext u; simp only [mem_filter, mem_Ico, lt_min_iff]; omega

lemma sum_tr (T : ℕ) (f : ℕ → ℝ) (s s' : ℕ) : ∑ u ∈ Ico s s', tr T f u = ∑ u ∈ Ico s (min s' T), f u := by
  unfold tr; rw [← Finset.sum_filter, filter_Ico_lt]

lemma sum_trI {κ : Type*} (T : ℕ) (f : ℕ → κ → ℝ) (x : κ) (s s' : ℕ) :
    ∑ u ∈ Ico s s', trI T f u x = ∑ u ∈ Ico s (min s' T), f u x := by
  unfold trI; rw [← Finset.sum_filter, filter_Ico_lt]

lemma sum_range_tr (T : ℕ) (f : ℕ → ℝ) : ∑ u ∈ range T, tr T f u = ∑ u ∈ range T, f u :=
  Finset.sum_congr rfl fun u hu => by simp [tr, Finset.mem_range.1 hu]

/-- The generic step: a two-sided interval inequality known for intervals inside `[0, T)` holds for the truncated
sequences on every interval, if its slack is monotone in the length and nonnegative. -/
lemma tr_ineq {T : ℕ} (P : ℕ → ℕ → Prop) (hP : ∀ s s' m, s ≤ m → m ≤ s' → P s s' → P s m)
    (a b : ℕ → ℝ) (w : ℕ → ℝ) (hw0 : 0 ≤ w 0) (hwm : Monotone w)
    (h : ∀ s s', s ≤ s' → s' ≤ T → P s s' → ∑ u ∈ Ico s s', a u ≤ ∑ u ∈ Ico s s', b u + w (s' - s))
    {s s' : ℕ} (hss : s ≤ s') (hp : P s s') :
    ∑ u ∈ Ico s s', tr T a u ≤ ∑ u ∈ Ico s s', tr T b u + w (s' - s) := by
  rw [sum_tr, sum_tr]
  by_cases hm : s ≤ min s' T
  · have := h s (min s' T) hm (min_le_right _ _) (hP s s' _ hm (min_le_left _ _) hp)
    exact this.trans (by gcongr; exact hwm (by omega))
  · rw [Ico_eq_empty (by omega), sum_empty, sum_empty]
    have := hw0.trans (hwm (Nat.zero_le (s' - s)))
    linarith

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E : ι → ℕ} {thr0 : ι → ℕ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
  {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
  {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}

lemma presAct_mono {f : ι} {s s' m : ℕ} (hm : m ≤ s')
    (h : PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s') :
    PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s m :=
  ⟨fun u h1 h2 => h.1 u h1 (lt_of_lt_of_le h2 hm), fun u h1 h2 => h.2 u h1 (lt_of_lt_of_le h2 hm)⟩

variable (E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) in
/-- **P0186's per-run hypotheses restricted to the horizon `T`**: the same fields as `ActHyp`, but every interval
inequality only for `s' ≤ T`, and `hfake` only for `u < T`. The process fact `haux` (monotone retirement set) is
still asked at EVERY round `u` (not restricted to the horizon). -/
structure ActHypT (T : ℕ) (ℓ cI : ℕ → ι → ℝ) (A Atrue V cB drawn bpol Bhat : ℕ → ℝ) (α Γ : ℝ)
    (Ψ W WD WB : ℕ → ℝ) : Prop where
  hL : ∀ f s s', s ≤ s' → s' ≤ T → PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
    ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cI u f + α + ∑ u ∈ Ico s s', V u
  hIX : ∀ f s s', s ≤ s' → s' ≤ T → PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
    ∑ u ∈ Ico s s', cI u f ≤ ∑ u ∈ Ico s s', ℓ u f + Γ
  hlo : ∀ f s s', s ≤ s' → s' ≤ T → PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
    ∑ u ∈ Ico s s', ℓ u f ≤
      ∑ u ∈ Ico s s', incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) u f + W (s' - s)
  hLB : ∀ s s', s ≤ s' → s' ≤ T → ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cB u + α + ∑ u ∈ Ico s s', V u
  hIXB : ∀ s s', s ≤ s' → s' ≤ T → ∑ u ∈ Ico s s', cB u ≤ ∑ u ∈ Ico s s', drawn u + Γ
  hDr : ∀ s s', s ≤ s' → s' ≤ T → ∑ u ∈ Ico s s', drawn u ≤ ∑ u ∈ Ico s s', bpol u + WD (s' - s)
  hBh : ∀ s s', s ≤ s' → s' ≤ T → ∑ u ∈ Ico s s', bpol u ≤ ∑ u ∈ Ico s s', Bhat u + WB (s' - s)
  htrue : ∀ s s', s ≤ s' → s' ≤ T → ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', A u + Ψ (s' - s)
  hfake : ∀ f u, u < T → f ∈ (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ u).aux →
    drawn u ≤ incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) u f
  haux : ∀ u, (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ u).aux ⊆
    (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ (u + 1)).aux

/-- **Truncation gives P0186's `ActHyp`**: horizon-restricted hypotheses for the original sequences imply the
unrestricted ones for the sequences truncated to `[0, T)`, given nonnegative constants, monotone nonnegative
widths and nonnegative data increments after `T` (the actual run's data and fake increments). -/
theorem actHyp_tr {T : ℕ} {ℓ cI : ℕ → ι → ℝ} {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ : ℝ}
    {Ψ W WD WB : ℕ → ℝ}
    (H : ActHypT E thr0 θ R K D Lv Bt lev upd aux0 ωs φ T ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (hα : 0 ≤ α) (hΓ : 0 ≤ Γ) (hW0 : 0 ≤ W 0) (hWm : Monotone W) (hWD0 : 0 ≤ WD 0)
    (hWDm : Monotone WD) (hWB0 : 0 ≤ WB 0) (hWBm : Monotone WB)
    (hinc : ∀ u f, T ≤ u → 0 ≤ incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) u f) :
    ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ (trI T ℓ) (trI T cI) (tr T A) (tr T A) (tr T V) (tr T cB)
      (tr T drawn) (tr T bpol) (tr T Bhat) α Γ 0 W WD WB := by
  -- constant slack, V on the right: `Σ a ≤ Σ b + c + Σ V`
  have hcV : ∀ (P : ℕ → ℕ → Prop), (∀ s s' m, s ≤ m → m ≤ s' → P s s' → P s m) → ∀ (a b : ℕ → ℝ) (c : ℝ),
      0 ≤ c → (∀ s s', s ≤ s' → s' ≤ T → P s s' →
        ∑ u ∈ Ico s s', a u ≤ ∑ u ∈ Ico s s', b u + c + ∑ u ∈ Ico s s', V u) →
      ∀ s s', s ≤ s' → P s s' →
        ∑ u ∈ Ico s s', tr T a u ≤ ∑ u ∈ Ico s s', tr T b u + c + ∑ u ∈ Ico s s', tr T V u := by
    intro P hP a b c hc h s s' hss hp
    rw [sum_tr, sum_tr, sum_tr]
    by_cases hm : s ≤ min s' T
    · exact h s _ hm (min_le_right _ _) (hP s s' _ hm (min_le_left _ _) hp)
    · rw [Ico_eq_empty (by omega)]; simp [hc]
  have hc' : ∀ (P : ℕ → ℕ → Prop), (∀ s s' m, s ≤ m → m ≤ s' → P s s' → P s m) → ∀ (a b : ℕ → ℝ) (c : ℝ),
      0 ≤ c → (∀ s s', s ≤ s' → s' ≤ T → P s s' → ∑ u ∈ Ico s s', a u ≤ ∑ u ∈ Ico s s', b u + c) →
      ∀ s s', s ≤ s' → P s s' → ∑ u ∈ Ico s s', tr T a u ≤ ∑ u ∈ Ico s s', tr T b u + c := by
    intro P hP a b c hc h s s' hss hp
    rw [sum_tr, sum_tr]
    by_cases hm : s ≤ min s' T
    · exact h s _ hm (min_le_right _ _) (hP s s' _ hm (min_le_left _ _) hp)
    · rw [Ico_eq_empty (by omega)]; simp [hc]
  have hPA : ∀ f s s' m, s ≤ m → m ≤ s' → PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s m := fun f s s' m _ hm h => presAct_mono hm h
  have hTr : ∀ s s' m : ℕ, s ≤ m → m ≤ s' → True → True := fun _ _ _ _ _ _ => trivial
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f s s' hss hp
    have := hcV (PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f) (hPA f) A (fun u => cI u f) α hα
      (H.hL f) s s' hss hp
    simpa [tr, trI] using this
  · intro f s s' hss hp
    have := hc' (PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f) (hPA f) (fun u => cI u f) (fun u => ℓ u f) Γ hΓ
      (H.hIX f) s s' hss hp
    simpa [tr, trI] using this
  · intro f s s' hss hp
    rw [sum_trI]
    by_cases hm : s ≤ min s' T
    · have h1 := H.hlo f s (min s' T) hm (min_le_right _ _) (presAct_mono (min_le_left _ _) hp)
      have h2 : ∑ u ∈ Ico s (min s' T), incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) u f ≤
          ∑ u ∈ Ico s s', incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) u f := by
        rw [← Finset.sum_Ico_consecutive _ hm (min_le_left s' T)]
        have : 0 ≤ ∑ u ∈ Ico (min s' T) s', incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) u f :=
          Finset.sum_nonneg fun u hu => hinc u f (by
            have := (Finset.mem_Ico.1 hu).1
            rcases le_total s' T with h | h
            · rw [min_eq_left h] at this; have := (Finset.mem_Ico.1 hu).2; omega
            · rwa [min_eq_right h] at this)
        linarith
      have h3 : W (min s' T - s) ≤ W (s' - s) := hWm (by omega)
      linarith
    · rw [Ico_eq_empty (by omega), sum_empty]
      have hs : T ≤ s := by omega
      have : 0 ≤ ∑ u ∈ Ico s s', incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) u f :=
        Finset.sum_nonneg fun u hu => hinc u f (hs.trans (Finset.mem_Ico.1 hu).1)
      have : 0 ≤ W (s' - s) := hW0.trans (hWm (Nat.zero_le _))
      linarith
  · intro s s' hss
    exact hcV (fun _ _ => True) hTr A cB α hα (fun s s' h1 h2 _ => H.hLB s s' h1 h2) s s' hss trivial
  · intro s s' hss
    exact hc' (fun _ _ => True) hTr cB drawn Γ hΓ (fun s s' h1 h2 _ => H.hIXB s s' h1 h2) s s' hss trivial
  · intro s s' hss
    exact tr_ineq (fun _ _ => True) hTr drawn bpol WD hWD0 hWDm (fun s s' h1 h2 _ => H.hDr s s' h1 h2) hss trivial
  · intro s s' hss
    exact tr_ineq (fun _ _ => True) hTr bpol Bhat WB hWB0 hWBm (fun s s' h1 h2 _ => H.hBh s s' h1 h2) hss trivial
  · intro s s' _; simp
  · intro f u hu
    unfold tr
    split_ifs with h
    · exact H.hfake f u h hu
    · exact hinc u f (by omega)
  · exact H.haux

/-- The length-dependent `htrue` of `ActHypT` for the truncated sequences, on every interval. -/
theorem htrue_tr {T : ℕ} {ℓ cI : ℕ → ι → ℝ} {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ : ℝ}
    {Ψ W WD WB : ℕ → ℝ}
    (H : ActHypT E thr0 θ R K D Lv Bt lev upd aux0 ωs φ T ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (hΨ0 : 0 ≤ Ψ 0) (hΨm : Monotone Ψ) {s s' : ℕ} (hss : s ≤ s') :
    ∑ u ∈ Ico s s', tr T Atrue u ≤ ∑ u ∈ Ico s s', tr T A u + Ψ (s' - s) :=
  tr_ineq (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) Atrue A Ψ hΨ0 hΨm
    (fun s s' h1 h2 _ => H.htrue s s' h1 h2) hss trivial

variable {U : ι → ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {A0 : ι → Finset ι}

/-- A record's run retires its copy only at boundaries `≤ T`. -/
lemma retAt_le {T : ℕ} {c : ι} {e : ℕ} (h : RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ c e) : e ≤ T := by
  unfold RetAt at h
  split_ifs at h
  · unfold aRet at h
    split_ifs at h with hh
    · cases h; exact (Nat.find_spec hh).2.1
  · unfold Pool.P0168.retT at h
    split_ifs at h with hh
    · cases h; exact (Nat.find_spec hh).2.1

/-- **P0186's per-run walk bound with a LENGTH-DEPENDENT `Ψ`.** P0186's `ActHyp` has a constant `Ψ` in `htrue`
(`Σ Atrue ≤ Σ A + Ψ` on every interval); its certificates use `htrue` only on the record interval `[E c, e)`. So
`ActHyp` with `Atrue := A` and `Ψ := 0` (no `htrue` content) plus a length-dependent `htrueL` give the same walk
bound with `Ψ (len)` charged per record: `hf` and `hΛ` read `Ψ n` at the record length `n`. -/
theorem run_bound_mix_len {T : ℕ} (hB : Pool.P0065.BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (hT : Bt 0 ∣ T) (cstar : ℕ → ℕ → ι)
    (hE : ∀ j a, j < D → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j < D → Bt j ∣ a → a < T → thr0 (cstar j a) = j)
    (hcoup : ∀ j a, j < D → Bt j ∣ a → a < T → ωs (cstar j a) = false →
      Coup E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a))
    (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ) (hg : ∀ j a u, j < D → Bt j ∣ a → a < T → ℓ u (cstar j a) = g u)
    (A Atrue V cB drawn bpol Bhat : ℕ → ℝ) {α Γ Bep : ℝ} (Ψ W WD WB : ℕ → ℝ) (Λ : ℕ → ℕ → ℝ)
    (hα : 0 ≤ α) (hΓ : 0 ≤ Γ) (hW0 : ∀ n, 0 ≤ W n) (hWm : Monotone W) (hθ : 0 ≤ θ) (hR1 : 1 ≤ R)
    (H : ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A A V cB drawn bpol Bhat α Γ 0 W WD WB)
    (htrueL : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', A u + Ψ (s' - s))
    (hup : ∀ j a, j < D → Bt j ∣ a → a < T → ∀ e, a ≤ e → e ≤ T →
      (∀ u, a < u → u < e → cstar j a ∉ recAux E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a) u) →
      ∑ u ∈ Ico a e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a)) u (cstar j a) ≤
        ∑ u ∈ Ico a e, ℓ u (cstar j a) + W (e - a))
    (hrule : ∀ j a, j < D → Bt j ∣ a → a < T → ∀ e,
      RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ (cstar j a) e →
      Λ (min (curT E thr0 D Bt (cstar j a) e) (D - 1)) (e - a) ≤
        ∑ u ∈ Ico a e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a)) u (cstar j a) -
          ∑ u ∈ Ico a e, Bhat u)
    (hBep : ∀ u, Atrue u - g u - V u ≤ Bep)
    (f a : ℕ → ℝ) (c : ℝ) (w : ℕ → ℝ)
    (ha : ∀ j < D, 0 ≤ a j) (hc0 : 0 ≤ c)
    (hbig : ∀ j < D, ∀ n : ℕ, Bt j ≤ n → f n ≤ n * a j)
    (hsmall : ∀ n : ℕ, n < Bt (D - 1) → f n ≤ c)
    (hf : ∀ n, θ + R * (2 * α + 2 * Γ + W n) + W n + Ψ n ≤ f n)
    (hfB : Bep * Bt (D - 1) ≤ f (Bt (D - 1)))
    (hΛ : ∀ j n, Ψ n + α + Γ + WD n + WB n + W n + w j ≤ Λ j n)
    (hw : ∀ i < D, ∑ j ∈ Finset.Ico 1 D, (if i ≤ j - 1 then (Bt (j - 1) : ℝ) * a j else 0) +
      (if i ≤ D - 1 then c else 0) ≤ w i) :
    ∑ u ∈ Finset.range T, (Atrue u - g u - V u) ≤
      T * a 0 + ∑ j ∈ Finset.Ico 1 D, (Bt (j - 1) : ℝ) *
          (nBadB T Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ))
            (j - 1) : ℝ) * a j +
        (nBadB T Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ))
          (D - 1) : ℝ) * c := by
  have hD := hB.hD
  have hH := hypB_outMix_grid (θ := θ) (R := R) (upd := upd) (aux0 := aux0) (ωs := ωs) (φ := φ)
    hB hLv hlev hT cstar U A0 hE hthr
  have hB1 : Bt (D - 1) = 1 := hB.last
  obtain ⟨-, hok, -, -⟩ := theWalkB_spec hH
  have hgrid : ∀ x ∈ theWalkB D T Bt
      (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ)) (fun _ => .bad),
      x.free = false := fun x hx => walkB_grid_free hB1 _ 0 0 x hx
  have key := Pool.P0184.walk_sum_fin hH (fun u => Atrue u - g u - V u) f a c 0 w ha hc0 hbig hsmall ?_ ?_ ?_ hw
  · simpa using key
  · -- counted records
    intro x hx hct
    have hfr := hgrid x hx
    obtain ⟨hlvl, hdvd, hout⟩ := (hok x hx).grid hfr
    have hlt := (hok x hx).lt
    have hle := (hok x hx).le
    have hsT : x.start < T := lt_of_lt_of_le hlt hle
    rcases hx' : x.out with e | ⟨e, j⟩ | _
    · have he := (hok x hx).cov e hx'
      rw [hx'] at hout
      set cc := cstar x.lvl x.start
      have hEc := hE x.lvl x.start hlvl hdvd hsT
      have hcert := cov_cert_mix (upd := upd) (aux0 := aux0) (U := U) (A0 := A0) (T := T) hD hLv hlev
        (c := cc) (by rw [hthr x.lvl x.start hlvl hdvd hsT]; exact hlvl)
        (by rw [hthr x.lvl x.start hlvl hdvd hsT, hEc]; exact hdvd) (by rw [hEc]; exact hsT.le)
        (hcoup x.lvl x.start hlvl hdvd hsT) H hα hΓ hW0 hWm hθ hR1
        (by rw [hEc]; exact hup x.lvl x.start hlvl hdvd hsT) hout
      obtain ⟨hle1, -, hcost⟩ := hcert
      have htl := htrueL (E cc) e hle1
      rw [hEc, he] at hcost htl
      rw [Finset.sum_congr rfl fun u _ => by rw [hg x.lvl x.start u hlvl hdvd hsT]] at hcost
      have hfl := hf (x.stop - x.start)
      simp only [Finset.sum_sub_distrib] at hcost ⊢
      unfold len
      linarith
    · simp [counted, hx'] at hct
    · obtain ⟨hst, hl1⟩ := (hok x hx).bad hx'
      rw [hfr] at hst; simp only [Bool.false_eq_true, if_false] at hst
      have hlv : x.lvl = D - 1 := by have := hl1 hfr; omega
      rw [hlv] at hst
      have hlen : len x = Bt (D - 1) := by unfold len; omega
      have h1 : ∑ u ∈ Ico x.start x.stop, (Atrue u - g u - V u) ≤ ∑ _u ∈ Ico x.start x.stop, Bep :=
        Finset.sum_le_sum fun u _ => hBep u
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
      rw [hlen]
      have : ((x.stop - x.start : ℕ) : ℝ) = (Bt (D - 1) : ℝ) := by rw [hst]; push_cast; simp
      rw [this] at h1
      linarith
  · -- (b″)-records
    intro x hx e i hx'
    have hfr := hgrid x hx
    obtain ⟨hlvl, hdvd, hout⟩ := (hok x hx).grid hfr
    have hlt := (hok x hx).lt
    have hle := (hok x hx).le
    have hsT : x.start < T := lt_of_lt_of_le hlt hle
    have he := (hok x hx).bev e i hx'
    rw [hx'] at hout
    set cc := cstar x.lvl x.start
    have hEc := hE x.lvl x.start hlvl hdvd hsT
    have hcert := bev_cert_mix (U := U) (A0 := A0) (T := T) (c := cc) Λ H
      (by rw [hEc]; exact hrule x.lvl x.start hlvl hdvd hsT)
      (by rw [hEc]; exact hup x.lvl x.start hlvl hdvd hsT) hout
    obtain ⟨hlt1, -, hcost⟩ := hcert
    have htl := htrueL (E cc) e hlt1.le
    rw [hEc, he] at hcost htl
    rw [Finset.sum_congr rfl fun u _ => by rw [hg x.lvl x.start u hlvl hdvd hsT]] at hcost
    have hl := hΛ i (x.stop - x.start)
    simp only [Finset.sum_sub_distrib] at hcost ⊢
    linarith
  · intro x hx hfb
    have hfr := hgrid x hx
    simp [Pool.P0184.freeBad, hfr] at hfb
    split at hfb <;> simp_all

/-- **P0186's per-run bound from horizon-restricted hypotheses with a length-dependent `Ψ`**
(`run_bound_mix_len` applied to the sequences truncated to `[0, T)`): every learner/IX/tail input is needed only on
intervals inside `[0, T)`, the comparator identity and the per-round bound `Bep` only before `T` (plus `0 ≤ Bep`),
`htrue` with the length-dependent width `Ψ (s' − s)`, and the conclusion is for the original sequences. -/
theorem run_bound_mix_tr {T : ℕ} (hB : Pool.P0065.BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (hT : Bt 0 ∣ T) (cstar : ℕ → ℕ → ι)
    (hE : ∀ j a, j < D → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j < D → Bt j ∣ a → a < T → thr0 (cstar j a) = j)
    (hcoup : ∀ j a, j < D → Bt j ∣ a → a < T → ωs (cstar j a) = false →
      Coup E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a))
    (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ)
    (hg : ∀ j a u, j < D → Bt j ∣ a → a < T → u < T → ℓ u (cstar j a) = g u)
    (A Atrue V cB drawn bpol Bhat : ℕ → ℝ) {α Γ Bep : ℝ} (Ψ W WD WB : ℕ → ℝ) (Λ : ℕ → ℕ → ℝ)
    (hα : 0 ≤ α) (hΓ : 0 ≤ Γ) (hΨ0 : 0 ≤ Ψ 0) (hΨm : Monotone Ψ) (hW0 : ∀ n, 0 ≤ W n) (hWm : Monotone W)
    (hWD0 : 0 ≤ WD 0) (hWDm : Monotone WD) (hWB0 : 0 ≤ WB 0) (hWBm : Monotone WB) (hθ : 0 ≤ θ) (hR1 : 1 ≤ R)
    (H : ActHypT E thr0 θ R K D Lv Bt lev upd aux0 ωs φ T ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (hinc : ∀ u f, T ≤ u → 0 ≤ incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) u f)
    (hup : ∀ j a, j < D → Bt j ∣ a → a < T → ∀ e, a ≤ e → e ≤ T →
      (∀ u, a < u → u < e → cstar j a ∉ recAux E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a) u) →
      ∑ u ∈ Ico a e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a)) u (cstar j a) ≤
        ∑ u ∈ Ico a e, ℓ u (cstar j a) + W (e - a))
    (hrule : ∀ j a, j < D → Bt j ∣ a → a < T → ∀ e,
      RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ (cstar j a) e →
      Λ (min (curT E thr0 D Bt (cstar j a) e) (D - 1)) (e - a) ≤
        ∑ u ∈ Ico a e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a)) u (cstar j a) -
          ∑ u ∈ Ico a e, Bhat u)
    (hBep : ∀ u, u < T → Atrue u - g u - V u ≤ Bep) (hBep0 : 0 ≤ Bep)
    (f a : ℕ → ℝ) (c : ℝ) (w : ℕ → ℝ)
    (ha : ∀ j < D, 0 ≤ a j) (hc0 : 0 ≤ c)
    (hbig : ∀ j < D, ∀ n : ℕ, Bt j ≤ n → f n ≤ n * a j)
    (hsmall : ∀ n : ℕ, n < Bt (D - 1) → f n ≤ c)
    (hf : ∀ n, θ + R * (2 * α + 2 * Γ + W n) + W n + Ψ n ≤ f n)
    (hfB : Bep * Bt (D - 1) ≤ f (Bt (D - 1)))
    (hΛ : ∀ j n, Ψ n + α + Γ + WD n + WB n + W n + w j ≤ Λ j n)
    (hw : ∀ i < D, ∑ j ∈ Finset.Ico 1 D, (if i ≤ j - 1 then (Bt (j - 1) : ℝ) * a j else 0) +
      (if i ≤ D - 1 then c else 0) ≤ w i) :
    ∑ u ∈ Finset.range T, (Atrue u - g u - V u) ≤
      T * a 0 + ∑ j ∈ Finset.Ico 1 D, (Bt (j - 1) : ℝ) *
          (nBadB T Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ))
            (j - 1) : ℝ) * a j +
        (nBadB T Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ))
          (D - 1) : ℝ) * c := by
  have Htr := actHyp_tr H hα hΓ (hW0 0) hWm hWD0 hWDm hWB0 hWBm hinc
  have key := run_bound_mix_len (U := U) (A0 := A0) hB hLv hlev hT cstar hE hthr hcoup (trI T ℓ) (trI T cI)
    (tr T g)
    (fun j a u hj ha' haT => by
      unfold trI tr; split_ifs with hu
      · exact hg j a u hj ha' haT hu
      · rfl)
    (tr T A) (tr T Atrue) (tr T V) (tr T cB) (tr T drawn) (tr T bpol) (tr T Bhat) Ψ W WD WB Λ hα hΓ hW0 hWm
    hθ hR1 Htr (fun s s' hss => htrue_tr H hΨ0 hΨm hss)
    (fun j a hj ha' haT e hae heT hact => by
      have := hup j a hj ha' haT e hae heT hact
      have heq : ∑ u ∈ Ico a e, trI T ℓ u (cstar j a) = ∑ u ∈ Ico a e, ℓ u (cstar j a) :=
        Finset.sum_congr rfl fun u hu => by simp [trI, show u < T by have := (Finset.mem_Ico.1 hu).2; omega]
      rw [heq]; exact this)
    (fun j a hj ha' haT e hret => by
      have heT := retAt_le hret
      have heq : ∑ u ∈ Ico a e, tr T Bhat u = ∑ u ∈ Ico a e, Bhat u :=
        Finset.sum_congr rfl fun u hu => by simp [tr, show u < T by have := (Finset.mem_Ico.1 hu).2; omega]
      rw [heq]; exact hrule j a hj ha' haT e hret)
    (fun u => by
      unfold tr; split_ifs with hu
      · exact hBep u hu
      · simpa using hBep0)
    f a c w ha hc0 hbig hsmall hf hfB hΛ hw
  have heq : ∑ u ∈ Finset.range T, (tr T Atrue u - tr T g u - tr T V u) =
      ∑ u ∈ Finset.range T, (Atrue u - g u - V u) :=
    Finset.sum_congr rfl fun u hu => by simp [tr, Finset.mem_range.1 hu]
  rw [← heq]; exact key

end Pool.P0229
