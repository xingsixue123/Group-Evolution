import Pool.P0186.OutMix
import Pool.P0184.WalkFin
import Pool.P0148.Cert
import Pool.P0074.Cert
import Pool.P0105.FOConc

/-!
# Record certificates of the mixed walk outcomes (Design Z, P0166's C9, deterministic part)
-/

namespace Pool.P0186

open Finset Pool.P0156 Pool.P0095 Pool.P0065 Pool.P0052 Pool.P0042 Pool.P0034 Pool.P0030 Pool.P0168
  Pool.P0135

section NoFree

variable {R T : ℕ} {B : ℕ → ℕ} {t : ℕ → ℕ → Out} {g : ℕ → Out}

/-- With a one-unit finest epoch every walk position is on the grid, so no record is free. -/
theorem walkB_grid_free (hB1 : B (R - 1) = 1) :
    ∀ (fuel u ℓ : ℕ), ∀ x ∈ walkB R T B t g fuel (.grid u ℓ), x.free = false
  | 0, u, ℓ => by simp [walkB]
  | f + 1, u, ℓ => by
    intro x hx
    have hnext : ∀ e, next R B e = .grid e (Pool.P0057.canon R B e) := fun e => by
      unfold next; rw [if_pos (by rw [hB1]; exact one_dvd e)]
    simp only [walkB] at hx
    by_cases hT : T ≤ u
    · rw [if_pos hT] at hx; simp at hx
    rw [if_neg hT] at hx
    rcases ht : t u ℓ with e | ⟨e, j⟩ | _ <;> rw [ht] at hx <;> simp only at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · rw [hnext] at hx; exact walkB_grid_free hB1 f _ _ x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · rw [hnext] at hx; exact walkB_grid_free hB1 f _ _ x hx
    · by_cases hl : ℓ + 1 < R
      · rw [if_pos hl] at hx; exact walkB_grid_free hB1 f _ _ x hx
      · rw [if_neg hl] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · rw [hnext] at hx; exact walkB_grid_free hB1 f _ _ x hx

theorem countP_freeBad_eq_zero (hB1 : B (R - 1) = 1) :
    (theWalkB R T B t g).countP Pool.P0184.freeBad = 0 := by
  rw [List.countP_eq_zero]
  intro x hx
  have := walkB_grid_free (t := t) (g := g) (T := T) hB1 _ 0 0 x hx
  simp [Pool.P0184.freeBad, this]
  split <;> simp

end NoFree

section Cert

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E : ι → ℕ} {thr0 : ι → ℕ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
  {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
  {U : ι → ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {A0 : ι → Finset ι}
  {T : ℕ} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}

variable (E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ) in
/-- The data of the record of copy `c`: the actual run's realized data if `c` is sampled, its own forced run's
otherwise. -/
noncomputable def recD (c : ι) : ι → ℕ → ℝ :=
  if ωs c = true then gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ
  else fChat E thr0 θ R K D Lv Bt lev (U c) (A0 c) ωs φ c

variable (E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) in
/-- `f` is in the actual run's start pools at every unit of `[s, s')`. -/
def PresA (f : ι) (s s' : ℕ) : Prop :=
  ∀ u, s ≤ u → u < s' → ∃ r ℓ, f ∈ startPools E thr0 D Lv Bt ωs u
    (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ u).pools r ℓ

/-- Coupling of an unsampled copy's forced run with the actual run (e.g. P0176's `dz_forced_erase` + `dz_free_eq`):
pools differ only by the copy, data agree off the copy. -/
def Coup (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ)
    (upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι) (aux0 : Finset ι)
    (U : ι → ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι) (A0 : ι → Finset ι)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (c : ι) : Prop :=
  ∀ a, (∀ r ℓ, ((fRun E thr0 θ R K D Lv Bt lev (U c) (A0 c) ωs φ c a).pools r ℓ).erase c =
      (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ a).pools r ℓ) ∧
    ∀ x, x ≠ c → ∀ t, (fRun E thr0 θ R K D Lv Bt lev (U c) (A0 c) ωs φ c a).est x t =
      (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ a).est x t

lemma fChat_eq_of_coup {c : ι} (hc : Coup E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ c) {x : ι} (hx : x ≠ c) :
    fChat E thr0 θ R K D Lv Bt lev (U c) (A0 c) ωs φ c x = gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ x := by
  funext t
  exact (hc t).2 x hx t

lemma gChat_zero (x : ι) : gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ x 0 = 0 := rfl

/-- Presence propagates back to the entry: a copy in the actual start pools at `x` is there at every `u ∈ [E f, x]`. -/
lemma presA_of_start (hD : 0 < D) {f : ι} {x : ℕ}
    (h : ∃ r ℓ, f ∈ startPools E thr0 D Lv Bt ωs x (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ x).pools r ℓ)
    {s s' : ℕ} (hs : E f ≤ s) (hs' : s' ≤ x + 1) : PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' := by
  intro u h1 h2
  have h' : ∃ r ℓ, f ∈ startPools E thr0 D Lv Bt ωs x (tpools E thr0 (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ)
      θ R K D Lv Bt lev ωs φ x) r ℓ := by rw [← gRun_pools_eq]; exact h
  have := Pool.P0074.present_back (C := gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) (θ := θ) (R := R) (lev := lev)
    hD (x - u) x u (by omega) (by omega) h'
  rw [← gRun_pools_eq] at this
  exact this

/-- The actual-run presence of a sampled copy that is never removed before `T`. -/
lemma presA_alive (hD : 0 < D) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) {c : ι} (hs : ωs c = true)
    (hthr : thr0 c < D) (hent : Bt (thr0 c) ∣ E c)
    (hrem : aRem E thr0 θ R K D Lv Bt lev upd aux0 T ωs φ c = none) :
    PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ c (E c) T := by
  classical
  intro u h1 h2
  rw [gRun_pools_eq]
  rcases h1.lt_or_eq with hlt | rfl
  · have hal : Alive E thr0 (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) θ R K D Lv Bt lev ωs φ u c := by
      unfold aRem at hrem
      split_ifs at hrem with hh
      push Not at hh
      have := hh u hlt h2.le
      rw [gRun_pools_eq] at this
      exact this
    exact salive_of_alive hD hLv hlev hal
  · exact salive_entry hD hLv hs hthr hent

open Pool.P0105 in
/-- **Covered-record certificate of the mixed outcomes.** A comparator copy `c` whose mixed outcome is `cov e` costs,
against its own true losses, at most `θ + R(α + Γ + W) + W + Ψ + Σ V` on `[E c, e)` (`W` at the record length),
given: the learner within `α + Σ V` of the IX data of every copy present in the actual start pools (`hL`), IX
one-sided (`hIX`), the slot lower tail of the actual data (`hlo`), the slot upper tail of the record's data (`hup`),
and `Σ Atrue ≤ Σ A + Ψ` (`htrue`); for an unsampled copy, its forced run is coupled with the actual run (`hcoup`).
Sampled copies: P0148's `cover_cert` in the actual run (P0168's `covered_of_removed_tpools`), or presence to `T`.
Unsampled: `cover_cert` on the forced run's data (P0168's `cov_certZ`), whose chain members are actual members with
the actual data. -/
theorem cov_cert_mix (hD : 0 < D) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) {c : ι} (hthr : thr0 c < D)
    (hent : Bt (thr0 c) ∣ E c) (hcT : E c ≤ T)
    (hcoup : ωs c = false → Coup E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ c)
    (ℓ cI : ℕ → ι → ℝ) (A Atrue V : ℕ → ℝ) {α Γ Ψ : ℝ} (W : ℕ → ℝ) (hα : 0 ≤ α) (hΓ : 0 ≤ Γ)
    (hW0 : ∀ n, 0 ≤ W n) (hWm : Monotone W) (hθ : 0 ≤ θ) (hR1 : 1 ≤ R)
    (hL : ∀ f s s', s ≤ s' → PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cI u f + α + ∑ u ∈ Ico s s', V u)
    (hIX : ∀ f s s', s ≤ s' → PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', cI u f ≤ ∑ u ∈ Ico s s', ℓ u f + Γ)
    (hlo : ∀ f s s', s ≤ s' → PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', ℓ u f ≤
        ∑ u ∈ Ico s s', incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) u f + W (s' - s))
    (hup : ∀ e, E c ≤ e → e ≤ T →
      ∑ u ∈ Ico (E c) e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ c) u c ≤
        ∑ u ∈ Ico (E c) e, ℓ u c + W (e - E c))
    (htrue : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', A u + Ψ)
    {e : ℕ} (h : outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ c = .cov e) :
    E c ≤ e ∧ e ≤ T ∧ ∑ u ∈ Ico (E c) e, (Atrue u - ℓ u c) ≤
      θ + R * (α + Γ + W (e - E c)) + W (e - E c) + Ψ + ∑ u ∈ Ico (E c) e, V u := by
  classical
  set CA := gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ with hCA
  have hWl : ∀ s s', E c ≤ s → s' ≤ e → W (s' - s) ≤ W (e - E c) := fun s s' h1 h2 => hWm (by omega)
  have hRW : (0 : ℝ) ≤ R * (α + Γ + W (e - E c)) := by
    have := hW0 (e - E c); positivity
  unfold outMix at h
  split_ifs at h with hs
  · -- sampled: the actual run
    have hrec : recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ c = CA := by simp [recD, hs, hCA]
    rcases outA_cov h with ⟨hev, -⟩ | ⟨heT, hrem, -⟩
    · obtain ⟨hae, heT, -, x, hxe, hx1, hxs, hxn, -⟩ := aRem_spec hD hLv hlev hs hthr hent hev
      subst hxe
      obtain ⟨-, Q', hQ', y, -, hcF, hcov⟩ := covered_of_removed_tpools hD hLv hlev hxs hxn
      rw [← cumL_incrOf (gChat E thr0 θ R K D Lv Bt lev upd aux0 ωs φ) (fun x => gChat_zero x)] at hcov
      have hc := Pool.P0148.cover_cert E (x + 1) ℓ cI (incrOf CA) A Atrue V hα hΓ (hW0 (x + 1 - E c))
        (fun f => PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f (max (E c) (E f)) (x + 1))
        (fun f hP s s' h1 h2 h3 h4 => hL f s s' h3 fun u hu1 hu2 => hP u (by omega) (by omega))
        (fun f hP s s' h1 h2 h3 h4 => hIX f s s' h3 fun u hu1 hu2 => hP u (by omega) (by omega))
        (fun f hP s s' h1 h2 h3 h4 => (hlo f s s' h3 fun u hu1 hu2 => hP u (by omega) (by omega)).trans
          (by linarith [hWl s s' h1 h4]))
        (fun f hf => by
          obtain ⟨j, hj⟩ := hQ' f (Finset.mem_filter.1 hf).1
          refine presA_of_start hD (x := x) ⟨curT E thr0 D Bt c x, j, ?_⟩ (le_max_right _ _) le_rfl
          rw [gRun_pools_eq]; exact hj)
        hcov (by have := hup (x + 1) (by omega) heT; rw [hrec] at this; exact this)
        (htrue _ _ (by omega))
      exact ⟨by omega, heT, by push_cast at hc ⊢; linarith⟩
    · subst heT
      have hP := presA_alive hD hLv hlev hs hthr hent hrem
      have h1 := hL c (E c) e (by omega) hP
      have h2 := hIX c (E c) e (by omega) hP
      have h3 := htrue (E c) e (by omega)
      have hW := hW0 (e - E c)
      have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
      have hRm : α + Γ + W (e - E c) ≤ R * (α + Γ + W (e - E c)) := by nlinarith
      rw [Finset.sum_sub_distrib]
      refine ⟨by omega, le_rfl, by linarith⟩
  · -- unsampled: the forced run, coupled with the actual run
    have hs' : ωs c = false := by simpa using hs
    have hcp := hcoup hs'
    have hrec : recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ c =
        fChat E thr0 θ R K D Lv Bt lev (U c) (A0 c) ωs φ c := by simp [recD, hs]
    obtain ⟨hae, heT, -, -, x, hxe, -, Q', hQ', y, -, hcF, hcov⟩ := cov_certZ hD hLv hlev hthr hent h
    subst hxe
    set CF := fChat E thr0 θ R K D Lv Bt lev (U c) (A0 c) ωs φ c with hCF
    have hCF0 : ∀ x, CF x 0 = 0 := fun _ => rfl
    rw [← cumL_incrOf CF hCF0] at hcov
    have hFne : ∀ f ∈ Fof Q' y, f ≠ c := fun f hf hfc => hcF (hfc ▸ hf)
    have hinc : ∀ f, f ≠ c → ∀ u, incrOf CF u f = incrOf CA u f := by
      intro f hf u; unfold incrOf; rw [hCF, fChat_eq_of_coup hcp hf]
    have hc := Pool.P0148.cover_cert E (x + 1) ℓ cI (incrOf CF) A Atrue V hα hΓ (hW0 (x + 1 - E c))
      (fun f => f ≠ c ∧ PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f (max (E c) (E f)) (x + 1))
      (fun f hP s s' h1 h2 h3 h4 => hL f s s' h3 fun u hu1 hu2 => hP.2 u (by omega) (by omega))
      (fun f hP s s' h1 h2 h3 h4 => hIX f s s' h3 fun u hu1 hu2 => hP.2 u (by omega) (by omega))
      (fun f hP s s' h1 h2 h3 h4 => by
        have := hlo f s s' h3 fun u hu1 hu2 => hP.2 u (by omega) (by omega)
        rw [Finset.sum_congr rfl fun u _ => hinc f hP.1 u]
        linarith [hWl s s' h1 h4])
      (fun f hf => by
        refine ⟨hFne f hf, ?_⟩
        obtain ⟨j, hj⟩ := hQ' f (Finset.mem_filter.1 hf).1
        refine presA_of_start hD (x := x) ⟨curT E thr0 D Bt c x, j, ?_⟩ (le_max_right _ _) le_rfl
        have hfe : f ∈ (startPools E thr0 D Lv Bt (forceS ωs c) x
            (fRun E thr0 θ R K D Lv Bt lev (U c) (A0 c) ωs φ c x).pools (curT E thr0 D Bt c x) j).erase c :=
          Finset.mem_erase.2 ⟨hFne f hf, hj⟩
        rw [startPools_erase c (forceS ωs c) ωs (fun z hz => by simp [forceS, Function.update_of_ne hz]) hs'] at hfe
        have hfun : (fun r ℓ => ((fRun E thr0 θ R K D Lv Bt lev (U c) (A0 c) ωs φ c x).pools r ℓ).erase c) =
            (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ x).pools := by
          funext r ℓ; exact (hcp x).1 r ℓ
        rw [hfun] at hfe
        exact hfe)
      hcov (by have := hup (x + 1) (by omega) heT; rw [hrec] at this; exact this)
      (htrue _ _ (by omega))
    exact ⟨by omega, heT, by push_cast at hc ⊢; linarith⟩

variable (E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ) in
/-- The record's run retires `c` first at `e`: the actual run for a sampled copy, its forced run otherwise. -/
def RetAt (c : ι) (e : ℕ) : Prop :=
  if ωs c = true then aRet E thr0 θ R K D Lv Bt lev upd aux0 T ωs φ c = some e
  else retT E thr0 θ R K D Lv Bt lev (U c) (A0 c) T ωs φ c = some e

lemma outMix_bev {c : ι} {e j : ℕ}
    (h : outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ c = .bev e j) :
    RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ c e ∧ E c < e ∧ e ≤ T ∧
      j = min (curT E thr0 D Bt c e) (D - 1) := by
  unfold outMix at h
  unfold RetAt
  split_ifs at h ⊢ with hs
  · obtain ⟨hr, hj, -⟩ := outA_bev h
    obtain ⟨h1, h2, -⟩ := aRet_spec hr
    exact ⟨hr, h1, h2, hj⟩
  · obtain ⟨hr, hj, -⟩ := outZ_bev h
    obtain ⟨h1, h2, -⟩ := retT_spec hr
    exact ⟨hr, h1, h2, hj⟩

open Pool.P0105 in
/-- **(b″)-record certificate of the mixed outcomes** (P0148's `bend_cert`): a comparator copy whose mixed outcome is
`bev e j` costs at most `Ψ + α + Σ V + Γ + W_D + W_B + W − Λ j (e − E c)` on `[E c, e)` (widths at the record
length), given the learner against the always-present base meta-arm (`hLB`), its IX (`hIXB`), the draw and base
widths (`hDr`, `hBh`), the rule (b″) in the record's run (`hrule`: retiring at `e` means the record's slot data minus
BASE's estimate since entry reach the margin `Λ`), the slot upper tail of the record's data (`hup`) and
`Σ Atrue ≤ Σ A + Ψ`. -/
theorem bev_cert_mix {c : ι} (ℓ : ℕ → ι → ℝ) (A Atrue V cB drawn bpol Bhat : ℕ → ℝ) {α Γ Ψ : ℝ}
    (W WD WB : ℕ → ℝ) (Λ : ℕ → ℕ → ℝ)
    (hLB : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cB u + α + ∑ u ∈ Ico s s', V u)
    (hIXB : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', cB u ≤ ∑ u ∈ Ico s s', drawn u + Γ)
    (hDr : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', drawn u ≤ ∑ u ∈ Ico s s', bpol u + WD (s' - s))
    (hBh : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', bpol u ≤ ∑ u ∈ Ico s s', Bhat u + WB (s' - s))
    (hrule : ∀ e, RetAt E thr0 θ R K D Lv Bt lev upd aux0 U A0 T ωs φ c e →
      Λ (min (curT E thr0 D Bt c e) (D - 1)) (e - E c) ≤
        ∑ u ∈ Ico (E c) e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ c) u c -
          ∑ u ∈ Ico (E c) e, Bhat u)
    (hup : ∀ e, E c ≤ e → e ≤ T →
      ∑ u ∈ Ico (E c) e, incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ c) u c ≤
        ∑ u ∈ Ico (E c) e, ℓ u c + W (e - E c))
    (htrue : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', A u + Ψ)
    {e j : ℕ} (h : outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) T ωs φ c = .bev e j) :
    E c < e ∧ e ≤ T ∧ ∑ u ∈ Ico (E c) e, (Atrue u - ℓ u c) ≤
      Ψ + α + ∑ u ∈ Ico (E c) e, V u + Γ + WD (e - E c) + WB (e - E c) + W (e - E c) - Λ j (e - E c) := by
  obtain ⟨hr, h1, h2, rfl⟩ := outMix_bev h
  refine ⟨h1, h2, ?_⟩
  exact Pool.P0148.bend_cert (E c) e A Atrue V cB drawn bpol Bhat
    (fun u => incrOf (recD E thr0 θ R K D Lv Bt lev upd aux0 U A0 ωs φ c) u c) (fun u => ℓ u c)
    (hLB _ _ h1.le) (hIXB _ _ h1.le) (hDr _ _ h1.le) (hBh _ _ h1.le) (hrule e hr) (hup e h1.le h2)
    (htrue _ _ h1.le)

end Cert

end Pool.P0186
