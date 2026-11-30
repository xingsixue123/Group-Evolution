import Pool.P0086.Asm
import Pool.P0135.WalkB
import Pool.P0156.ZRun

/-!
# Walk data of Design Z's retirement process satisfy P0135's `HypB` (P0166's component C6)

* `zOut`: generic walk data from per-opportunity runs of P0065's threaded process (any cover data `C τ r`,
  coins, filters) with an arbitrary retirement predicate `ret`: `bev e (curT c e)` if the copy retires at a first
  boundary `e ∈ (τ, T]` while in a pool; `cov e` if it leaves all pools at a first boundary `e ∈ (τ, T]` not after
  its first retirement; `bad` otherwise.
* `hypB_zOut`: these data satisfy P0135's `HypB` (with no free records, `g = fun _ => .bad`): covers by P0086's
  `actEv_spec` (P0065's `removal_hyp`), (b″)-ends by `curT_le_canonT`/`canonT_le_of_dvd` (no boundary of a level
  coarser than the copy's thread at `e` lies in `(τ, e]`).
* `zOut_bad`, `zOut_bev`, `zOut_cov`: what each outcome means (presence, first retirement, removal).
* `next_grid`: with `Bt (D-1) = 1` (unit = finest epoch, P0166 §1.1) P0135's walk never visits a free position.
* Instance for P0156's `zRun`: `zW` (one forced copy-last run per opportunity, as in P0164), `hypB_zW`,
  `zW_bad_evict` (every bad walk point has `evict … = none` in its forced run), `zW_bad_unsampled` (at an UNSAMPLED
  opportunity a bad walk point is one of P0164's counted events; the converse fails, and bad walk points at SAMPLED
  opportunities are NOT bounded by P0164 and are left open here), `zW_bev`, `zW_cov`.
* `zOut_eq_bev_of`, `zOut_eq_cov_of`: the converse characterisations of the two non-bad outcomes.
-/

namespace Pool.P0182

open Pool.P0065 Pool.P0086 Pool.P0135

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}

section Generic

variable (E thr0 θ R K D Lv Bt lev)

open Classical in
/-- **Walk data from per-opportunity runs.** For the opportunity `(τ, r)` (copy `cstar r τ`), its own run has
cover data `C τ r`, coins `ωs τ r`, filters `φ τ r` and a retirement predicate `ret τ r y c` ("`c` is retired at
the boundary `y`"). The outcome is `bev e (curT c e)` if the copy retires at a first boundary `e ∈ (τ, T]` while
still in a pool, `cov e` if it is removed from all pools at a first boundary `e ∈ (τ, T]` no later than its first
retirement, and `bad` otherwise (never removed, never retired by `T`). -/
noncomputable def zOut (T : ℕ) (cstar : ℕ → ℕ → ι) (C : ℕ → ℕ → ι → ℕ → ℝ) (ωs : ℕ → ℕ → ι → Bool)
    (φ : ℕ → ℕ → ℕ → ℕ → ℕ → Fin K → ι → Bool) (ret : ℕ → ℕ → ℕ → ι → Prop) (τ r : ℕ) : Out :=
  if r < D ∧ Bt r ∣ τ ∧ τ < T then
    (if hr : ∃ y, τ < y ∧ y ≤ T ∧ ret τ r y (cstar r τ) then
      (if ∀ y, τ < y → y ≤ Nat.find hr →
          Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y (cstar r τ) then
        .bev (Nat.find hr) (curT E thr0 D Bt (cstar r τ) (Nat.find hr))
       else .cov (actEv E thr0 (C τ r) θ R K D Lv Bt lev T (ωs τ r) (φ τ r) (cstar r τ) τ))
     else if ∃ y, τ < y ∧ y ≤ T ∧ ¬ Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y (cstar r τ) then
        .cov (actEv E thr0 (C τ r) θ R K D Lv Bt lev T (ωs τ r) (φ τ r) (cstar r τ) τ)
      else .bad)
  else .bad

end Generic

variable {T : ℕ} {cstar : ℕ → ℕ → ι} {C : ℕ → ℕ → ι → ℕ → ℝ} {ωs : ℕ → ℕ → ι → Bool}
  {φ : ℕ → ℕ → ℕ → ℕ → ℕ → Fin K → ι → Bool} {ret : ℕ → ℕ → ℕ → ι → Prop}

/-- A `cov` outcome is the removal time `actEv` of the copy in its own run. -/
lemma zOut_cov_eq {τ r e : ℕ}
    (h : zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret τ r = .cov e) :
    e = actEv E thr0 (C τ r) θ R K D Lv Bt lev T (ωs τ r) (φ τ r) (cstar r τ) τ := by
  classical
  unfold zOut at h
  split_ifs at h <;> simp_all

/-- **The outcome data satisfy P0135's `HypB`** (no free records: `g = fun _ => .bad`). -/
theorem hypB_zOut (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) (hT : Bt 0 ∣ T)
    (hE : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → thr0 (cstar j a) = j)
    (hs : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → ωs a j (cstar j a) = true) :
    HypB D T Bt (zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret) (fun _ => .bad) := by
  classical
  have hD := hB.hD
  -- covered outcomes: the removal facts of `actEv`
  have key : ∀ τ r e, Bt r ∣ τ → τ < T → r < D →
      zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret τ r = .cov e →
      Bt r ∣ e ∧ τ + Bt r ≤ e ∧ e ≤ T ∧ ∀ i m, i < r → Bt i ∣ m → τ < m → m < e → Bt i ∣ e := by
    intro τ r e hd hτ hr he
    have hE' := hE r τ (by omega) hd hτ
    have hthr' := hthr r τ (by omega) hd hτ
    have hs' := hs r τ (by omega) hd hτ
    rw [zOut_cov_eq he]
    have := actEv_spec (E := E) (thr0 := thr0) (C := C τ r) (θ := θ) (R := R) (lev := lev)
      (φ := φ τ r) hB hLv hlev hT hs'
      (by rw [hthr']; exact hr) (by rw [hthr', hE']; exact hd) (by rw [hE']; exact hτ)
    rw [hthr', hE'] at this
    exact this
  -- (b″) outcomes
  have keyb : ∀ τ r e j, Bt r ∣ τ → τ < T → r < D →
      zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret τ r = .bev e j →
      τ < e ∧ e ≤ T ∧ j = curT E thr0 D Bt (cstar r τ) e := by
    intro τ r e j hd hτ hr he
    unfold zOut at he
    rw [ite_cond_eq_true _ _ (eq_true ⟨hr, hd, hτ⟩)] at he
    split_ifs at he with hr1 hr2
    · simp only [Out.bev.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨h1, h2, -⟩ := Nat.find_spec hr1
      exact ⟨h1, h2, rfl⟩
  exact {
    pos := hB.pos
    dvd := hB.dvd
    hR := hD
    hT := hT
    lb := fun τ r e hd hτ hr he => (key τ r e hd hτ hr he).2.1
    ub := fun τ r e hd hτ hr he => (key τ r e hd hτ hr he).2.2.1
    edvd := fun τ r e hd hτ hr he => (key τ r e hd hτ hr he).1
    align := fun τ r e hd hτ hr he j m hj hm h1 h2 => (key τ r e hd hτ hr he).2.2.2 j m hj hm h1 h2
    blt := by
      intro τ r e j hd hτ hr he
      obtain ⟨h1, h2, rfl⟩ := keyb τ r e j hd hτ hr he
      refine ⟨h1, h2, ?_⟩
      have := curT_le_thr0 (E := E) (thr0 := thr0) (D := D) (Bt := Bt) (cstar r τ) e
      rw [hthr r τ (by omega) hd hτ] at this
      exact this
    bnc := by
      intro τ r e j hd hτ hr he i m hi hm h1 h2
      obtain ⟨-, -, rfl⟩ := keyb τ r e j hd hτ hr he
      have hE' := hE r τ (by omega) hd hτ
      have hc := curT_le_canonT (E := E) (thr0 := thr0) (D := D) (Bt := Bt) (cstar r τ)
        (m := m) (y := e) (by rw [hE']; exact h1) h2
      have := canonT_le_of_dvd (D := D) hm
      omega
    flt := by intro u e _ h; simp at h
    falign := by intro u e _ h; simp at h
    fblt := by intro u e j _ h; simp at h
    fbnc := by intro u e j _ h; simp at h }

/-- **Bad outcomes are never removed by `T`** (the event counted by P0164/P0170, with `NE = T`). -/
theorem zOut_bad {τ r : ℕ} (hd : Bt r ∣ τ) (hτ : τ < T) (hr : r < D)
    (h : zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret τ r = .bad) :
    ∀ y, τ < y → y ≤ T → Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y (cstar r τ) := by
  classical
  unfold zOut at h
  rw [ite_cond_eq_true _ _ (eq_true ⟨hr, hd, hτ⟩)] at h
  split_ifs at h with h1 h2 h3
  intro y hy1 hy2
  by_contra hc
  exact h3 ⟨y, hy1, hy2, hc⟩

/-- **A (b″) outcome**: the copy is in a pool at every boundary of `(τ, e]`, retired at `e`, and not retired
before `e`. -/
theorem zOut_bev {τ r e j : ℕ} (hd : Bt r ∣ τ) (hτ : τ < T) (hr : r < D)
    (h : zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret τ r = .bev e j) :
    (∀ y, τ < y → y ≤ e → Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y (cstar r τ)) ∧
      ret τ r e (cstar r τ) ∧ (∀ y, τ < y → y < e → ¬ ret τ r y (cstar r τ)) ∧
      τ < e ∧ e ≤ T ∧ j = curT E thr0 D Bt (cstar r τ) e := by
  classical
  unfold zOut at h
  rw [ite_cond_eq_true _ _ (eq_true ⟨hr, hd, hτ⟩)] at h
  split_ifs at h with hr1 hr2
  simp only [Out.bev.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hr1
  refine ⟨hr2, h3, fun y hy1 hy2 hy3 => ?_, h1, h2, rfl⟩
  exact Nat.find_min hr1 hy2 ⟨hy1, by omega, hy3⟩

/-- **A cover outcome**: removed from all pools at `e` (first such boundary in `(τ, T]`), in a pool at every
boundary of `(τ, e)`, and not retired at any boundary of `(τ, e)`. -/
theorem zOut_cov (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) {τ r e : ℕ}
    (hd : Bt r ∣ τ) (hτ : τ < T) (hr : r < D)
    (h : zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret τ r = .cov e) :
    ¬ Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) e (cstar r τ) ∧ τ < e ∧ e ≤ T ∧
      (∀ y, τ < y → y < e → Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y (cstar r τ)) ∧
      (∀ y, τ < y → y < e → ¬ ret τ r y (cstar r τ)) := by
  classical
  have he := zOut_cov_eq h
  -- there is a removal in `(τ, T]`
  have hex : ∃ y, τ < y ∧ y ≤ T ∧
      ¬ Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y (cstar r τ) := by
    unfold zOut at h
    rw [ite_cond_eq_true _ _ (eq_true ⟨hr, hd, hτ⟩)] at h
    split_ifs at h with hr1 hr2 hr3
    · push Not at hr2
      obtain ⟨y, hy1, hy2, hy3⟩ := hr2
      exact ⟨y, hy1, le_trans hy2 (Nat.find_spec hr1).2.1, hy3⟩
    · exact hr3
  have hev : actEv E thr0 (C τ r) θ R K D Lv Bt lev T (ωs τ r) (φ τ r) (cstar r τ) τ = Nat.find hex := by
    unfold actEv; rw [dif_pos hex]
  rw [hev] at he
  subst he
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨h3, h1, h2, fun y hy1 hy2 => ?_, fun y hy1 hy2 hy3 => ?_⟩
  · by_contra hc
    exact Nat.find_min hex hy2 ⟨hy1, by omega, hc⟩
  · -- a retirement before the removal would give a (b″) outcome
    unfold zOut at h
    rw [ite_cond_eq_true _ _ (eq_true ⟨hr, hd, hτ⟩)] at h
    have hr1 : ∃ y, τ < y ∧ y ≤ T ∧ ret τ r y (cstar r τ) := ⟨y, hy1, by omega, hy3⟩
    rw [dif_pos hr1] at h
    have hfy : Nat.find hr1 ≤ y := Nat.find_min' hr1 ⟨hy1, by omega, hy3⟩
    have hall : ∀ y', τ < y' → y' ≤ Nat.find hr1 →
        Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y' (cstar r τ) := by
      intro y' h1' h2'
      by_contra hc
      exact Nat.find_min hex (by omega) ⟨h1', by omega, hc⟩
    rw [if_pos hall] at h
    simp at h


/-! ### Converse characterisations -/

/-- **A (b″) outcome from its defining facts.** -/
theorem zOut_eq_bev_of {τ r e : ℕ} (hg : r < D ∧ Bt r ∣ τ ∧ τ < T) (h1 : τ < e) (h2 : e ≤ T)
    (hret : ret τ r e (cstar r τ)) (hnot : ∀ y, τ < y → y < e → ¬ ret τ r y (cstar r τ))
    (hal : ∀ y, τ < y → y ≤ e → Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y (cstar r τ)) :
    zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret τ r = .bev e (curT E thr0 D Bt (cstar r τ) e) := by
  classical
  have hr1 : ∃ y, τ < y ∧ y ≤ T ∧ ret τ r y (cstar r τ) := ⟨e, h1, h2, hret⟩
  have hf : Nat.find hr1 = e := by
    refine le_antisymm (Nat.find_min' hr1 ⟨h1, h2, hret⟩) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨hf1, -, hf3⟩ := Nat.find_spec hr1
    exact hnot _ hf1 hlt hf3
  unfold zOut
  rw [if_pos hg, dif_pos hr1, if_pos (by rw [hf]; exact hal), hf]

/-- **A cover outcome from its defining facts.** -/
theorem zOut_eq_cov_of {τ r e : ℕ} (hg : r < D ∧ Bt r ∣ τ ∧ τ < T) (h1 : τ < e) (h2 : e ≤ T)
    (hna : ¬ Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) e (cstar r τ))
    (hal : ∀ y, τ < y → y < e → Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y (cstar r τ))
    (hnot : ∀ y, τ < y → y < e → ¬ ret τ r y (cstar r τ)) :
    zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret τ r = .cov e := by
  classical
  have hex : ∃ y, τ < y ∧ y ≤ T ∧
      ¬ Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y (cstar r τ) := ⟨e, h1, h2, hna⟩
  have hev : actEv E thr0 (C τ r) θ R K D Lv Bt lev T (ωs τ r) (φ τ r) (cstar r τ) τ = e := by
    unfold actEv
    rw [dif_pos hex]
    refine le_antisymm (Nat.find_min' hex ⟨h1, h2, hna⟩) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨hf1, -, hf3⟩ := Nat.find_spec hex
    exact hf3 (hal _ hf1 hlt)
  unfold zOut
  rw [if_pos hg]
  by_cases hr1 : ∃ y, τ < y ∧ y ≤ T ∧ ret τ r y (cstar r τ)
  · rw [dif_pos hr1]
    have hfe : e ≤ Nat.find hr1 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨hf1, -, hf3⟩ := Nat.find_spec hr1
      exact hnot _ hf1 hlt hf3
    have hnall : ¬ ∀ y, τ < y → y ≤ Nat.find hr1 →
        Alive E thr0 (C τ r) θ R K D Lv Bt lev (ωs τ r) (φ τ r) y (cstar r τ) :=
      fun h => hna (h e h1 hfe)
    rw [if_neg hnall, hev]
  · rw [dif_neg hr1, if_pos hex, hev]

/-! ### The walk never visits a free position (unit = finest epoch) -/

/-- With `Bt (D-1) = 1` every boundary is on the finest grid, so P0135's walk continues on the grid. -/
lemma next_grid (hB : BtHyp D Bt) (e : ℕ) : Pool.P0135.next D Bt e = .grid e (Pool.P0057.canon D Bt e) := by
  unfold Pool.P0135.next
  rw [hB.last]; simp

/-- Without retirement there is no (b″) outcome (negative control for the `bev` branch). -/
lemma zOut_ne_bev_of_noRet {τ r e j : ℕ} (hno : ∀ y, ¬ ret τ r y (cstar r τ)) :
    zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret τ r ≠ .bev e j := by
  classical
  intro h
  unfold zOut at h
  split_ifs at h with h0 hr1
  · exact hno _ (Nat.find_spec hr1).2.2

/-- Off the grid the outcome is `bad`. -/
lemma zOut_offgrid {τ r : ℕ} (h : ¬ (r < D ∧ Bt r ∣ τ ∧ τ < T)) :
    zOut E thr0 θ R K D Lv Bt lev T cstar C ωs φ ret τ r = .bad := by
  unfold zOut; rw [if_neg h]

/-! ### Instance: Design Z's retirement process (P0156's `zRun`), one forced copy-last run per opportunity -/

section ZRun

variable {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ)
  (lev : ℕ → ℕ → ℕ) (s : ℕ) (L : ℕ → ι → ℝ) (sl : ℕ → Fin s) (rh : ℕ → ι → (ℕ → ℝ) → Bool)

/-- The forced copy-last run of opportunity `(τ, r)` (as in P0164): copy `cstar r τ` forced in, never a filter,
last in the slot order. -/
noncomputable abbrev zForced (cstar : ℕ → ℕ → ι) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (τ r : ℕ) :
    ℕ → Pool.P0156.GSt ι (Finset ι) :=
  Pool.P0156.zRun E thr0 θ R K D Lv Bt lev s L (Pool.P0095.occLast s (cstar r τ)) sl rh
    (forceS ωs (cstar r τ)) (forceF K φ (cstar r τ))

/-- Its realized cover data (the run's own slot estimates, P0156's `gChat`). -/
noncomputable abbrev zData (cstar : ℕ → ℕ → ι) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (τ r : ℕ) :
    ι → ℕ → ℝ :=
  Pool.P0156.gChat E thr0 θ R K D Lv Bt lev (Pool.P0156.zUpd D Lv s L (Pool.P0095.occLast s (cstar r τ)) sl rh) ∅
    (forceS ωs (cstar r τ)) (forceF K φ (cstar r τ))

/-- **Design Z's walk data**: `zOut` with, for each opportunity, its forced copy-last `zRun`, its own data, and
retirement = membership in the run's retired set `aux`. -/
noncomputable def zW (T : ℕ) (cstar : ℕ → ℕ → ι) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) :
    ℕ → ℕ → Out :=
  zOut E thr0 θ R K D Lv Bt lev T cstar (zData E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ)
    (fun τ r => forceS ωs (cstar r τ)) (fun τ r => forceF K φ (cstar r τ))
    (fun τ r u x => x ∈ (zForced E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r u).aux)

variable {E thr0 θ R K D Lv Bt lev s L sl rh}

/-- `Alive` (P0065, on the run's own data) is membership in the forced run's pools (P0156 `gRun_pools_eq`). -/
lemma alive_iff_zForced {cstar : ℕ → ℕ → ι} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {τ r u : ℕ} {x : ι} :
    Alive E thr0 (zData E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r) θ R K D Lv Bt lev
        (forceS ωs (cstar r τ)) (forceF K φ (cstar r τ)) u x ↔
      ∃ r' ℓ, x ∈ (zForced E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r u).pools r' ℓ := by
  unfold Alive
  rw [Pool.P0156.gRun_pools_eq]

/-- **C6: Design Z's walk data satisfy P0135's `HypB`** (no free records). -/
theorem hypB_zW (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) {T : ℕ} (hT : Bt 0 ∣ T)
    (cstar : ℕ → ℕ → ι)
    (hE : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → thr0 (cstar j a) = j)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) :
    HypB D T Bt (zW E thr0 θ R K D Lv Bt lev s L sl rh T cstar ωs φ) (fun _ => .bad) :=
  hypB_zOut hB hLv hlev hT hE hthr (fun j a _ _ _ => by simp [forceS])

/-- **Every bad walk point has `evict … = none` in its forced run** (one direction only: a copy retired by (b″)
but never removed also has `evict … = none`, with walk outcome `bev`). -/
theorem zW_bad_evict {T : ℕ} {cstar : ℕ → ℕ → ι} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}
    {τ r : ℕ} (hd : Bt r ∣ τ) (hτ : τ < T) (hr : r < D)
    (h : zW E thr0 θ R K D Lv Bt lev s L sl rh T cstar ωs φ τ r = .bad) :
    evict E thr0 (zData E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r) θ R K D Lv Bt lev T cstar ωs φ r τ
      = none := by
  classical
  have hal := zOut_bad hd hτ hr h
  unfold evict
  rw [dif_neg]
  rintro ⟨y, h1, h2, h3⟩
  exact h3 (hal y h1 h2)

/-- **At an unsampled opportunity, a bad walk point is one of P0164's counted events** (the conjunction counted by
P0164's `count_bad_Z`: grid point, copy unsampled in the actual run, `evict … = none` in its forced run). At a
SAMPLED opportunity `zW` also uses the forced run, and such bad points are not bounded by P0164: their count is NOT
treated here. -/
theorem zW_bad_unsampled {T : ℕ} {cstar : ℕ → ℕ → ι} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}
    {τ r : ℕ} (hd : Bt r ∣ τ) (hτ : τ < T) (hr : r < D) (hc : ωs (cstar r τ) = false)
    (h : zW E thr0 θ R K D Lv Bt lev s L sl rh T cstar ωs φ τ r = .bad) :
    Bt r ∣ τ ∧ ωs (cstar r τ) = false ∧
      evict E thr0 (zData E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r) θ R K D Lv Bt lev T cstar ωs φ r τ
        = none :=
  ⟨hd, hc, zW_bad_evict hd hτ hr h⟩

/-- **A (b″) walk point**: the copy is in the forced run's pools at every boundary of `(τ, e]`, retired at `e`,
not retired before, and `j` is its thread at `e` (after the inheritance at `e`). -/
theorem zW_bev {T : ℕ} {cstar : ℕ → ℕ → ι} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}
    {τ r e j : ℕ} (hd : Bt r ∣ τ) (hτ : τ < T) (hr : r < D)
    (h : zW E thr0 θ R K D Lv Bt lev s L sl rh T cstar ωs φ τ r = .bev e j) :
    (∀ u, τ < u → u ≤ e → ∃ r' ℓ, cstar r τ ∈ (zForced E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r u).pools r' ℓ) ∧
      cstar r τ ∈ (zForced E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r e).aux ∧
      (∀ u, τ < u → u < e → cstar r τ ∉ (zForced E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r u).aux) ∧
      τ < e ∧ e ≤ T ∧ j = curT E thr0 D Bt (cstar r τ) e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := zOut_bev hd hτ hr h
  exact ⟨fun u hu1 hu2 => alive_iff_zForced.1 (h1 u hu1 hu2), h2, h3, h4, h5, h6⟩

/-- **A covered walk point**: the copy is in no pool of the forced run at `e`, in a pool at every boundary of
`(τ, e)`, and not retired at any boundary of `(τ, e)` (so its cover data on the record are genuine). -/
theorem zW_cov (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) {T : ℕ} {cstar : ℕ → ℕ → ι}
    {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {τ r e : ℕ} (hd : Bt r ∣ τ) (hτ : τ < T) (hr : r < D)
    (h : zW E thr0 θ R K D Lv Bt lev s L sl rh T cstar ωs φ τ r = .cov e) :
    (¬ ∃ r' ℓ, cstar r τ ∈ (zForced E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r e).pools r' ℓ) ∧
      τ < e ∧ e ≤ T ∧
      (∀ u, τ < u → u < e → ∃ r' ℓ, cstar r τ ∈ (zForced E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r u).pools r' ℓ) ∧
      (∀ u, τ < u → u < e → cstar r τ ∉ (zForced E thr0 θ R K D Lv Bt lev s L sl rh cstar ωs φ τ r u).aux) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := zOut_cov hB hLv hlev hd hτ hr h
  exact ⟨fun hc => h1 (alive_iff_zForced.2 hc), h2, h3, fun u hu1 hu2 => alive_iff_zForced.1 (h4 u hu1 hu2), h5⟩

end ZRun

end Pool.P0182
