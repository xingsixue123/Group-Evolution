import Pool.P0229.Trunc

/-!
# The walk on the coarse threads only (finest walk epoch `Bt (Rw - 1)`, comparator copies only below `Rw`)

P0065's `BtHyp.last` forces the finest THREAD to have epoch one unit. With P0194's units = rounds, P0186/P0229's walk
over all `D` threads therefore needs a comparator copy at every round (P0244's `finest_thread_dense`). Here the walk
runs only over the threads `0..Rw-1` (`Rw ≤ D`): its finest epoch is `Bt (Rw - 1)` (e.g. `B_min` rounds), comparator
copies are needed only for those threads, and the finer threads may stay empty.

* `walkB_grid_free_ends`: P0135's walk never leaves the grid of its finest level `B (R - 1)` if every (b″)-end of a
  grid copy lies on that grid (covers are on their thread's grid by `HypB.edvd`). Needed because `B (R - 1) = 1` no
  longer holds.
* `hypB_outMix_upto`: P0186's mixed outcomes satisfy `HypB Rw` given copies for the threads `< Rw` only.
* `run_bound_mix_upto` (P0186's `run_bound_mix`, constant `Ψ`), `run_bound_mix_len_upto`, `run_bound_mix_tr_upto`
  (P0229's length-dependent `Ψ` and horizon-restricted hypotheses): the same per-run bounds with walk levels `Rw`,
  under the extra hypothesis `hret` that every comparator copy's retirement time is a multiple of `Bt (Rw - 1)`
  (true when (b″) is checked only at multiples of `B_min = Bt (Rw - 1)`, as in P0181/P0194). The finest bad records
  have length `Bt (Rw - 1)` and the bad counts `nBadB j` are needed only for `j < Rw`.
-/

namespace Pool.P0260

open Finset Pool.P0156 Pool.P0095 Pool.P0065 Pool.P0052 Pool.P0042 Pool.P0034 Pool.P0030 Pool.P0168
  Pool.P0135 Pool.P0105 Pool.P0186 Pool.P0229

section NoFree

variable {R T : ℕ} {B : ℕ → ℕ} {t : ℕ → ℕ → Out} {g : ℕ → Out}

/-- If every (b″)-end of a grid copy lies on the finest walk grid `B (R - 1)`, the walk never leaves the grid. -/
theorem walkB_grid_free_ends (h : HypB R T B t g)
    (hend : ∀ u ℓ e j, ℓ < R → B ℓ ∣ u → u < T → t u ℓ = .bev e j → B (R - 1) ∣ e) :
    ∀ (fuel u ℓ : ℕ), ℓ < R → B ℓ ∣ u → ∀ x ∈ walkB R T B t g fuel (.grid u ℓ), x.free = false
  | 0, u, ℓ, _, _ => by simp [walkB]
  | f + 1, u, ℓ, hℓ, hu => by
    intro x hx
    have hR := h.hR
    have hlast : B (R - 1) ∣ B ℓ := Pool.P0057.dvd_of_le h.base (by omega) (by omega)
    simp only [walkB] at hx
    by_cases hT : T ≤ u
    · rw [if_pos hT] at hx; simp at hx
    rw [if_neg hT] at hx
    have huT : u < T := by omega
    have hrec : ∀ e, B (R - 1) ∣ e → ∀ x ∈ walkB R T B t g f (next R B e), x.free = false := by
      intro e he x hx
      have hn : next R B e = .grid e (Pool.P0057.canon R B e) := by unfold next; rw [if_pos he]
      rw [hn] at hx
      obtain ⟨h1, h2⟩ := Pool.P0057.canon_spec h.base he
      exact walkB_grid_free_ends h hend f _ _ h1 h2 x hx
    rcases ht : t u ℓ with e | ⟨e, j⟩ | _ <;> rw [ht] at hx <;> simp only at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact hrec e (hlast.trans (h.edvd u ℓ e hu huT hℓ ht)) x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact hrec e (hend u ℓ e j hℓ hu huT ht) x hx
    · by_cases hl : ℓ + 1 < R
      · rw [if_pos hl] at hx
        exact walkB_grid_free_ends h hend f _ _ hl ((h.dvd ℓ hl).trans hu) x hx
      · rw [if_neg hl] at hx
        have hlR : ℓ = R - 1 := by omega
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · refine hrec _ ?_ x hx
          rw [hlR] at hu ⊢
          exact dvd_add hu dvd_rfl

end NoFree


section Hyp

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E : ι → ℕ} {thr0 : ι → ℕ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
  {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
  {T : ℕ} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}

/-- **The mixed outcomes satisfy `HypB` on the coarse threads `0..Rw-1` only** (walk levels `Rw ≤ D`, finest walk
epoch `Bt (Rw - 1)`); comparator copies are needed only for the threads `< Rw`. -/
theorem hypB_outMix_upto (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (hT : Bt 0 ∣ T) {Rw : ℕ} (hRw0 : 0 < Rw) (hRw : Rw ≤ D) (cstar : ℕ → ℕ → ι)
    (U : ι → ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι) (A : ι → Finset ι)
    (hE : ∀ j a, j < Rw → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j < Rw → Bt j ∣ a → a < T → thr0 (cstar j a) = j) :
    Pool.P0135.HypB Rw T Bt
      (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A (D - 1) T ωs φ (cstar r τ))
      (fun _ => .bad) := by
  have hcv : ∀ τ r e, Bt r ∣ τ → τ < T → r < Rw →
      outMix E thr0 θ R K D Lv Bt lev upd aux0 U A (D - 1) T ωs φ (cstar r τ) = .cov e →
      τ + Bt r ≤ e ∧ e ≤ T ∧ Bt r ∣ e ∧ ∀ j m, j < r → Bt j ∣ m → τ < m → m < e → Bt j ∣ e := by
    intro τ r e hd hτ hr h
    have hE' := hE r τ hr hd hτ
    have hthr' := hthr r τ hr hd hτ
    unfold outMix at h; split_ifs at h with hs
    · have := outA_cov_sched hB hLv hlev hT hs (by rw [hthr']; omega) (by rw [hthr', hE']; exact hd)
        (by rw [hE']; exact hτ) h
      rw [hthr', hE'] at this
      exact ⟨this.2.2.1, this.1, this.2.1, this.2.2.2⟩
    · have := cov_sched hB hLv hlev (by rw [hthr']; omega) (by rw [hthr', hE']; exact hd) h
      rw [hthr', hE'] at this
      exact ⟨this.2.2.2.1, this.2.1, this.2.2.1, this.2.2.2.2.1⟩
  have hbb : ∀ τ r e j, Bt r ∣ τ → τ < T → r < Rw →
      outMix E thr0 θ R K D Lv Bt lev upd aux0 U A (D - 1) T ωs φ (cstar r τ) = .bev e j →
      (τ < e ∧ e ≤ T ∧ j ≤ r) ∧ ∀ i m, i < j → Bt i ∣ m → τ < m → m ≤ e → False := by
    intro τ r e j hd hτ hr h
    have hE' := hE r τ hr hd hτ
    have hthr' := hthr r τ hr hd hτ
    have hle := curT_le_thr0 (E := E) (thr0 := thr0) (D := D) (Bt := Bt) (cstar r τ) e
    rw [hthr'] at hle
    unfold outMix at h; split_ifs at h with hs
    · obtain ⟨hev, rfl, -⟩ := outA_bev h
      obtain ⟨hae, heT, -⟩ := aRet_spec hev
      exact ⟨⟨hE' ▸ hae, heT, by omega⟩, fun i m hi hm h1 h2 =>
        nob_of_le_curT (cstar r τ) (min_le_left _ _) hi hm (by rw [hE']; exact h1) h2⟩
    · obtain ⟨hev, rfl, -⟩ := outZ_bev h
      obtain ⟨hae, heT, -⟩ := retT_spec hev
      exact ⟨⟨hE' ▸ hae, heT, by omega⟩, fun i m hi hm h1 h2 =>
        nob_of_le_curT (cstar r τ) (min_le_left _ _) hi hm (by rw [hE']; exact h1) h2⟩
  exact
    { pos := hB.pos, dvd := fun r hr => hB.dvd r (by omega), hR := hRw0, hT := hT
      lb := fun τ r e hd hτ hr h => (hcv τ r e hd hτ hr h).1
      ub := fun τ r e hd hτ hr h => (hcv τ r e hd hτ hr h).2.1
      edvd := fun τ r e hd hτ hr h => (hcv τ r e hd hτ hr h).2.2.1
      align := fun τ r e hd hτ hr h => (hcv τ r e hd hτ hr h).2.2.2
      blt := fun τ r e j hd hτ hr h => (hbb τ r e j hd hτ hr h).1
      bnc := fun τ r e j hd hτ hr h => (hbb τ r e j hd hτ hr h).2
      flt := fun _ _ _ h => (by cases h), falign := fun _ _ _ h => (by cases h)
      fblt := fun _ _ _ _ h => (by cases h), fbnc := fun _ _ _ _ h => (by cases h) }

end Hyp


section Run

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E : ι → ℕ} {thr0 : ι → ℕ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
  {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
  {U : ι → ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {A0 : ι → Finset ι}
  {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}

theorem run_bound_mix_upto {T : ℕ} (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) (hT : Bt 0 ∣ T)
    {Rw : ℕ} (hRw0 : 0 < Rw) (hRw : Rw ≤ D) (cstar : ℕ → ℕ → ι)
    (hE : ∀ j a, j < Rw → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j < Rw → Bt j ∣ a → a < T → thr0 (cstar j a) = j)
    (hcoup : ∀ j a, j < Rw → Bt j ∣ a → a < T → ωs (cstar j a) = false →
      Coup E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a))
    (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ) (hg : ∀ j a u, j < Rw → Bt j ∣ a → a < T → ℓ u (cstar j a) = g u)
    (A Atrue V cB drawn bpol Bhat : ℕ → ℝ) {α Γ Ψ Bep : ℝ} (W WD WB : ℕ → ℝ) (Λ : ℕ → ℕ → ℝ)
    (hα : 0 ≤ α) (hΓ : 0 ≤ Γ) (hW0 : ∀ n, 0 ≤ W n) (hWm : Monotone W) (hθ : 0 ≤ θ) (hR1 : 1 ≤ R)
    (H : ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (hup : ∀ j a, j < Rw → Bt j ∣ a → a < T → ∀ e, a ≤ e → e ≤ T →
      (∀ u, a < u → u < e → cstar j a ∉ recAux E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a) u) →
      ∑ u ∈ Ico a e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a)) u (cstar j a) ≤
        ∑ u ∈ Ico a e, ℓ u (cstar j a) + W (e - a))
    (hrule : ∀ j a, j < Rw → Bt j ∣ a → a < T → ∀ e,
      RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ (cstar j a) e →
      Λ (min (curT E thr0 D Bt (cstar j a) e) (D - 1)) (e - a) ≤
        ∑ u ∈ Ico a e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a)) u (cstar j a) -
          ∑ u ∈ Ico a e, Bhat u)
    (hBep : ∀ u, Atrue u - g u - V u ≤ Bep)
    (f a : ℕ → ℝ) (c : ℝ) (w : ℕ → ℝ)
    (ha : ∀ j < Rw, 0 ≤ a j) (hc0 : 0 ≤ c)
    (hbig : ∀ j < Rw, ∀ n : ℕ, Bt j ≤ n → f n ≤ n * a j)
    (hsmall : ∀ n : ℕ, n < Bt (Rw - 1) → f n ≤ c)
    (hf : ∀ n, θ + R * (2 * α + 2 * Γ + W n) + W n + Ψ ≤ f n)
    (hfB : Bep * Bt (Rw - 1) ≤ f (Bt (Rw - 1)))
    (hΛ : ∀ j n, Ψ + α + Γ + WD n + WB n + W n + w j ≤ Λ j n)
    (hw : ∀ i < Rw, ∑ j ∈ Finset.Ico 1 Rw, (if i ≤ j - 1 then (Bt (j - 1) : ℝ) * a j else 0) +
      (if i ≤ Rw - 1 then c else 0) ≤ w i)
    (hret : ∀ j a, j < Rw → Bt j ∣ a → a < T → ∀ e,
      RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ (cstar j a) e → Bt (Rw - 1) ∣ e) :
    ∑ u ∈ Finset.range T, (Atrue u - g u - V u) ≤
      T * a 0 + ∑ j ∈ Finset.Ico 1 Rw, (Bt (j - 1) : ℝ) *
          (nBadB T Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ))
            (j - 1) : ℝ) * a j +
        (nBadB T Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ))
          (Rw - 1) : ℝ) * c := by
  have hD := hB.hD
  have hH := hypB_outMix_upto (θ := θ) (R := R) (upd := upd) (aux0 := aux0) (ωs := ωs) (φ := φ)
    hB hLv hlev hT hRw0 hRw cstar U A0 hE hthr
  obtain ⟨-, hok, -, -⟩ := theWalkB_spec hH
  have hend : ∀ u ℓ e j, ℓ < Rw → Bt ℓ ∣ u → u < T →
      outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar ℓ u) = .bev e j →
      Bt (Rw - 1) ∣ e := fun u ℓ e j hl hd hu h =>
    hret ℓ u hl hd hu e (outMix_bev h).1
  have hgrid : ∀ x ∈ theWalkB Rw T Bt
      (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ)) (fun _ => .bad),
      x.free = false := fun x hx => walkB_grid_free_ends hH hend _ 0 0 hRw0 (dvd_zero _) x hx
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
        (c := cc) (by rw [hthr x.lvl x.start hlvl hdvd hsT]; omega)
        (by rw [hthr x.lvl x.start hlvl hdvd hsT, hEc]; exact hdvd) (by rw [hEc]; exact hsT.le)
        (hcoup x.lvl x.start hlvl hdvd hsT) H hα hΓ hW0 hWm hθ hR1
        (by rw [hEc]; exact hup x.lvl x.start hlvl hdvd hsT) hout
      obtain ⟨-, -, hcost⟩ := hcert
      rw [hEc, he] at hcost
      rw [Finset.sum_congr rfl fun u _ => by rw [hg x.lvl x.start u hlvl hdvd hsT]] at hcost
      have hfl := hf (x.stop - x.start)
      simp only [Finset.sum_sub_distrib] at hcost ⊢
      unfold len
      linarith
    · simp [counted, hx'] at hct
    · obtain ⟨hst, hl1⟩ := (hok x hx).bad hx'
      rw [hfr] at hst; simp only [Bool.false_eq_true, if_false] at hst
      have hlv : x.lvl = Rw - 1 := by have := hl1 hfr; omega
      rw [hlv] at hst
      have hlen : len x = Bt (Rw - 1) := by unfold len; omega
      have h1 : ∑ u ∈ Ico x.start x.stop, (Atrue u - g u - V u) ≤ ∑ _u ∈ Ico x.start x.stop, Bep :=
        Finset.sum_le_sum fun u _ => hBep u
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
      rw [hlen]
      have : ((x.stop - x.start : ℕ) : ℝ) = (Bt (Rw - 1) : ℝ) := by rw [hst]; push_cast; simp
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
    obtain ⟨-, -, hcost⟩ := hcert
    rw [hEc, he] at hcost
    rw [Finset.sum_congr rfl fun u _ => by rw [hg x.lvl x.start u hlvl hdvd hsT]] at hcost
    have hl := hΛ i (x.stop - x.start)
    simp only [Finset.sum_sub_distrib] at hcost ⊢
    linarith
  · intro x hx hfb
    have hfr := hgrid x hx
    simp [Pool.P0184.freeBad, hfr] at hfb
    split at hfb <;> simp_all


/-- **P0186's per-run walk bound with a LENGTH-DEPENDENT `Ψ`.** P0186's `ActHyp` has a constant `Ψ` in `htrue`
(`Σ Atrue ≤ Σ A + Ψ` on every interval); its certificates use `htrue` only on the record interval `[E c, e)`. So
`ActHyp` with `Atrue := A` and `Ψ := 0` (no `htrue` content) plus a length-dependent `htrueL` give the same walk
bound with `Ψ (len)` charged per record: `hf` and `hΛ` read `Ψ n` at the record length `n`. -/
theorem run_bound_mix_len_upto {T : ℕ} (hB : Pool.P0065.BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (hT : Bt 0 ∣ T) {Rw : ℕ} (hRw0 : 0 < Rw) (hRw : Rw ≤ D) (cstar : ℕ → ℕ → ι)
    (hE : ∀ j a, j < Rw → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j < Rw → Bt j ∣ a → a < T → thr0 (cstar j a) = j)
    (hcoup : ∀ j a, j < Rw → Bt j ∣ a → a < T → ωs (cstar j a) = false →
      Coup E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a))
    (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ) (hg : ∀ j a u, j < Rw → Bt j ∣ a → a < T → ℓ u (cstar j a) = g u)
    (A Atrue V cB drawn bpol Bhat : ℕ → ℝ) {α Γ Bep : ℝ} (Ψ W WD WB : ℕ → ℝ) (Λ : ℕ → ℕ → ℝ)
    (hα : 0 ≤ α) (hΓ : 0 ≤ Γ) (hW0 : ∀ n, 0 ≤ W n) (hWm : Monotone W) (hθ : 0 ≤ θ) (hR1 : 1 ≤ R)
    (H : ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A A V cB drawn bpol Bhat α Γ 0 W WD WB)
    (htrueL : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', A u + Ψ (s' - s))
    (hup : ∀ j a, j < Rw → Bt j ∣ a → a < T → ∀ e, a ≤ e → e ≤ T →
      (∀ u, a < u → u < e → cstar j a ∉ recAux E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a) u) →
      ∑ u ∈ Ico a e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a)) u (cstar j a) ≤
        ∑ u ∈ Ico a e, ℓ u (cstar j a) + W (e - a))
    (hrule : ∀ j a, j < Rw → Bt j ∣ a → a < T → ∀ e,
      RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ (cstar j a) e →
      Λ (min (curT E thr0 D Bt (cstar j a) e) (D - 1)) (e - a) ≤
        ∑ u ∈ Ico a e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a)) u (cstar j a) -
          ∑ u ∈ Ico a e, Bhat u)
    (hBep : ∀ u, Atrue u - g u - V u ≤ Bep)
    (f a : ℕ → ℝ) (c : ℝ) (w : ℕ → ℝ)
    (ha : ∀ j < Rw, 0 ≤ a j) (hc0 : 0 ≤ c)
    (hbig : ∀ j < Rw, ∀ n : ℕ, Bt j ≤ n → f n ≤ n * a j)
    (hsmall : ∀ n : ℕ, n < Bt (Rw - 1) → f n ≤ c)
    (hf : ∀ n, θ + R * (2 * α + 2 * Γ + W n) + W n + Ψ n ≤ f n)
    (hfB : Bep * Bt (Rw - 1) ≤ f (Bt (Rw - 1)))
    (hΛ : ∀ j n, Ψ n + α + Γ + WD n + WB n + W n + w j ≤ Λ j n)
    (hw : ∀ i < Rw, ∑ j ∈ Finset.Ico 1 Rw, (if i ≤ j - 1 then (Bt (j - 1) : ℝ) * a j else 0) +
      (if i ≤ Rw - 1 then c else 0) ≤ w i)
    (hret : ∀ j a, j < Rw → Bt j ∣ a → a < T → ∀ e,
      RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ (cstar j a) e → Bt (Rw - 1) ∣ e) :
    ∑ u ∈ Finset.range T, (Atrue u - g u - V u) ≤
      T * a 0 + ∑ j ∈ Finset.Ico 1 Rw, (Bt (j - 1) : ℝ) *
          (nBadB T Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ))
            (j - 1) : ℝ) * a j +
        (nBadB T Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ))
          (Rw - 1) : ℝ) * c := by
  have hD := hB.hD
  have hH := hypB_outMix_upto (θ := θ) (R := R) (upd := upd) (aux0 := aux0) (ωs := ωs) (φ := φ)
    hB hLv hlev hT hRw0 hRw cstar U A0 hE hthr
  obtain ⟨-, hok, -, -⟩ := theWalkB_spec hH
  have hend : ∀ u ℓ e j, ℓ < Rw → Bt ℓ ∣ u → u < T →
      outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar ℓ u) = .bev e j →
      Bt (Rw - 1) ∣ e := fun u ℓ e j hl hd hu h =>
    hret ℓ u hl hd hu e (outMix_bev h).1
  have hgrid : ∀ x ∈ theWalkB Rw T Bt
      (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ)) (fun _ => .bad),
      x.free = false := fun x hx => walkB_grid_free_ends hH hend _ 0 0 hRw0 (dvd_zero _) x hx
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
        (c := cc) (by rw [hthr x.lvl x.start hlvl hdvd hsT]; omega)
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
      have hlv : x.lvl = Rw - 1 := by have := hl1 hfr; omega
      rw [hlv] at hst
      have hlen : len x = Bt (Rw - 1) := by unfold len; omega
      have h1 : ∑ u ∈ Ico x.start x.stop, (Atrue u - g u - V u) ≤ ∑ _u ∈ Ico x.start x.stop, Bep :=
        Finset.sum_le_sum fun u _ => hBep u
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
      rw [hlen]
      have : ((x.stop - x.start : ℕ) : ℝ) = (Bt (Rw - 1) : ℝ) := by rw [hst]; push_cast; simp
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
theorem run_bound_mix_tr_upto {T : ℕ} (hB : Pool.P0065.BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (hT : Bt 0 ∣ T) {Rw : ℕ} (hRw0 : 0 < Rw) (hRw : Rw ≤ D) (cstar : ℕ → ℕ → ι)
    (hE : ∀ j a, j < Rw → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j < Rw → Bt j ∣ a → a < T → thr0 (cstar j a) = j)
    (hcoup : ∀ j a, j < Rw → Bt j ∣ a → a < T → ωs (cstar j a) = false →
      Coup E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a))
    (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ)
    (hg : ∀ j a u, j < Rw → Bt j ∣ a → a < T → u < T → ℓ u (cstar j a) = g u)
    (A Atrue V cB drawn bpol Bhat : ℕ → ℝ) {α Γ Bep : ℝ} (Ψ W WD WB : ℕ → ℝ) (Λ : ℕ → ℕ → ℝ)
    (hα : 0 ≤ α) (hΓ : 0 ≤ Γ) (hΨ0 : 0 ≤ Ψ 0) (hΨm : Monotone Ψ) (hW0 : ∀ n, 0 ≤ W n) (hWm : Monotone W)
    (hWD0 : 0 ≤ WD 0) (hWDm : Monotone WD) (hWB0 : 0 ≤ WB 0) (hWBm : Monotone WB) (hθ : 0 ≤ θ) (hR1 : 1 ≤ R)
    (H : ActHypT E thr0 θ R K D Lv Bt lev upd aux0 ωs φ T ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (hinc : ∀ u f, T ≤ u → 0 ≤ incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) u f)
    (hup : ∀ j a, j < Rw → Bt j ∣ a → a < T → ∀ e, a ≤ e → e ≤ T →
      (∀ u, a < u → u < e → cstar j a ∉ recAux E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a) u) →
      ∑ u ∈ Ico a e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a)) u (cstar j a) ≤
        ∑ u ∈ Ico a e, ℓ u (cstar j a) + W (e - a))
    (hrule : ∀ j a, j < Rw → Bt j ∣ a → a < T → ∀ e,
      RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ (cstar j a) e →
      Λ (min (curT E thr0 D Bt (cstar j a) e) (D - 1)) (e - a) ≤
        ∑ u ∈ Ico a e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ (cstar j a)) u (cstar j a) -
          ∑ u ∈ Ico a e, Bhat u)
    (hBep : ∀ u, u < T → Atrue u - g u - V u ≤ Bep) (hBep0 : 0 ≤ Bep)
    (f a : ℕ → ℝ) (c : ℝ) (w : ℕ → ℝ)
    (ha : ∀ j < Rw, 0 ≤ a j) (hc0 : 0 ≤ c)
    (hbig : ∀ j < Rw, ∀ n : ℕ, Bt j ≤ n → f n ≤ n * a j)
    (hsmall : ∀ n : ℕ, n < Bt (Rw - 1) → f n ≤ c)
    (hf : ∀ n, θ + R * (2 * α + 2 * Γ + W n) + W n + Ψ n ≤ f n)
    (hfB : Bep * Bt (Rw - 1) ≤ f (Bt (Rw - 1)))
    (hΛ : ∀ j n, Ψ n + α + Γ + WD n + WB n + W n + w j ≤ Λ j n)
    (hw : ∀ i < Rw, ∑ j ∈ Finset.Ico 1 Rw, (if i ≤ j - 1 then (Bt (j - 1) : ℝ) * a j else 0) +
      (if i ≤ Rw - 1 then c else 0) ≤ w i)
    (hret : ∀ j a, j < Rw → Bt j ∣ a → a < T → ∀ e,
      RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ (cstar j a) e → Bt (Rw - 1) ∣ e) :
    ∑ u ∈ Finset.range T, (Atrue u - g u - V u) ≤
      T * a 0 + ∑ j ∈ Finset.Ico 1 Rw, (Bt (j - 1) : ℝ) *
          (nBadB T Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ))
            (j - 1) : ℝ) * a j +
        (nBadB T Bt (fun τ r => outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ (cstar r τ))
          (Rw - 1) : ℝ) * c := by
  have Htr := actHyp_tr H hα hΓ (hW0 0) hWm hWD0 hWDm hWB0 hWBm hinc
  have key := run_bound_mix_len_upto (U := U) (A0 := A0) hB hLv hlev hT hRw0 hRw cstar hE hthr hcoup (trI T ℓ) (trI T cI)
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
    f a c w ha hc0 hbig hsmall hf hfB hΛ hw hret
  have heq : ∑ u ∈ Finset.range T, (tr T Atrue u - tr T g u - tr T V u) =
      ∑ u ∈ Finset.range T, (Atrue u - g u - V u) :=
    Finset.sum_congr rfl fun u hu => by simp [tr, Finset.mem_range.1 hu]
  rw [← heq]; exact key



end Run

end Pool.P0260
