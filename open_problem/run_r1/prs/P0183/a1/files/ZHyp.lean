import Pool.P0164.ZCount
import Pool.P0135.WalkB

/-!
# Walk outcomes of Design Z's retirement process satisfy P0135's `HypB` (P0166's component C6)
-/

namespace Pool.P0183

open Finset Pool.P0095 Pool.P0065 Pool.P0156 Pool.P0135

variable {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ)
  (lev : ℕ → ℕ → ℕ) (s : ℕ) (L : ℕ → ι → ℝ) (rh : ℕ → ι → (ℕ → ℝ) → Bool) (y : ℕ → Fin s)
  (T : ℕ) (cstar : ℕ → ℕ → ι) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool)

/-- The forced copy-last retirement run of the comparator copy `cstar j a` (thread `j`, entry `a`):
the copy is forced in as a never-filter copy and occupies the last slot (P0164's forced run). -/
noncomputable abbrev fz (j a : ℕ) : ℕ → GSt ι (Finset ι) :=
  zRun E thr0 θ R K D Lv Bt lev s L (occLast s (cstar j a)) y rh (forceS ωs (cstar j a)) (forceF K φ (cstar j a))

/-- The cover data of that forced run (its own realized estimates, retired copies at fake `+1`). -/
noncomputable abbrev Cz (j a : ℕ) : ι → ℕ → ℝ :=
  gChat E thr0 θ R K D Lv Bt lev (zUpd D Lv s L (occLast s (cstar j a)) y rh) ∅ (forceS ωs (cstar j a))
    (forceF K φ (cstar j a))

open Classical in
/-- Retirement time of the comparator copy in its forced run: the first boundary `e ∈ (a, T]` at which it is in the
retired set, if any. -/
noncomputable def retT (j a : ℕ) : Option ℕ :=
  if h : ∃ e, a < e ∧ e ≤ T ∧ cstar j a ∈ (fz E thr0 θ R K D Lv Bt lev s L rh y cstar ωs φ j a e).aux then
    some (Nat.find h) else none

/-- **Walk outcome** of the grid opportunity "copy entering thread `r` at boundary `τ`" (P0135's `t τ r`), read in
its own forced run: (b″)-retirement first (record end `e`, thread `curT` after the inheritance at `e`); otherwise the
first boundary at which a merge has removed it (P0065's `evict` on the forced run's data); otherwise bad. -/
noncomputable def zOut (τ r : ℕ) : Out :=
  match retT E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ r τ with
  | some e => .bev e (curT E thr0 D Bt (cstar r τ) e)
  | none =>
    match evict E thr0 (Cz E thr0 θ R K D Lv Bt lev s L rh y cstar ωs φ r τ) θ R K D Lv Bt lev T cstar ωs φ r τ with
    | some e => .cov e
    | none => .bad

lemma retT_spec {j a e : ℕ} (h : retT E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ j a = some e) :
    a < e ∧ e ≤ T := by
  classical
  unfold retT at h
  split_ifs at h with hex
  simp only [Option.some.injEq] at h
  obtain ⟨h1, h2, -⟩ := h ▸ Nat.find_spec hex
  exact ⟨h1, h2⟩

variable {E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ}

/-- **P0135's `HypB` holds for the retirement process's walk outcomes** (levels `0..D−1`, `B = Bt`), with no free
copies (`g = bad`: on P0166's unit grid every boundary is on the finest grid, `Bt (D−1) = 1`). -/
theorem hypB_zOut (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) (hT : Bt 0 ∣ T)
    (hE : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → thr0 (cstar j a) = j) :
    HypB D T Bt (zOut E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ) (fun _ => .bad) := by
  -- covered outcomes come from `evict` with `retT = none`
  have hcov : ∀ τ r e, Bt r ∣ τ → τ < T → r < D → zOut E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ τ r = .cov e →
      Bt r ∣ e ∧ τ + Bt r ≤ e ∧ e ≤ T ∧ ∀ i m, i < r → Bt i ∣ m → τ < m → m < e → Bt i ∣ e := by
    intro τ r e hd hτ hr he
    unfold zOut at he
    split at he
    · exact absurd he (by simp)
    · split at he
      · rename_i e' hev
        simp only [Out.cov.injEq] at he
        subst he
        exact hypI_evict.key hB hLv hlev cstar hE hthr ωs φ r τ e' (by omega) hd hτ hev
      · exact absurd he (by simp)
  -- retired outcomes
  have hbev : ∀ τ r e j, Bt r ∣ τ → τ < T → r < D →
      zOut E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ τ r = .bev e j →
      τ < e ∧ e ≤ T ∧ j = curT E thr0 D Bt (cstar r τ) e := by
    intro τ r e j hd hτ hr he
    unfold zOut at he
    split at he
    · rename_i e' hret
      simp only [Out.bev.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨(retT_spec E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ hret).1,
        (retT_spec E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ hret).2, rfl⟩
    · split at he <;> exact absurd he (by simp)
  refine
    { pos := hB.pos
      dvd := fun r hr => hB.dvd r hr
      hR := hB.hD
      hT := hT
      lb := fun τ r e hd hτ hr he => (hcov τ r e hd hτ hr he).2.1
      ub := fun τ r e hd hτ hr he => (hcov τ r e hd hτ hr he).2.2.1
      edvd := fun τ r e hd hτ hr he => (hcov τ r e hd hτ hr he).1
      align := fun τ r e hd hτ hr he => (hcov τ r e hd hτ hr he).2.2.2
      blt := ?_
      bnc := ?_
      flt := fun _ _ _ h => by simp at h
      falign := fun _ _ _ h => by simp at h
      fblt := fun _ _ _ _ h => by simp at h
      fbnc := fun _ _ _ _ h => by simp at h }
  · intro τ r e j hd hτ hr he
    obtain ⟨h1, h2, rfl⟩ := hbev τ r e j hd hτ hr he
    refine ⟨h1, h2, ?_⟩
    have := curT_le_thr0 (E := E) (thr0 := thr0) (D := D) (Bt := Bt) (cstar r τ) e
    rwa [hthr r τ (by omega) hd hτ] at this
  · intro τ r e j hd hτ hr he i m hi hm h1 h2
    obtain ⟨-, -, rfl⟩ := hbev τ r e j hd hτ hr he
    have hEc := hE r τ (by omega) hd hτ
    have hc1 := curT_le_canonT (E := E) (thr0 := thr0) (D := D) (Bt := Bt) (cstar r τ) (m := m) (y := e)
      (by rw [hEc]; exact h1) h2
    have hc2 := canonT_le_of_dvd (D := D) (Bt := Bt) hm
    omega

/-- Every walk outcome that is `bad` here is bad in P0164's sense (`evict = none` in the forced run), so P0164/P0170's
count of bad opportunities bounds the bad outcomes of the walk. -/
theorem evict_none_of_bad {τ r : ℕ}
    (h : zOut E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ τ r = .bad) :
    evict E thr0 (Cz E thr0 θ R K D Lv Bt lev s L rh y cstar ωs φ r τ) θ R K D Lv Bt lev T cstar ωs φ r τ = none := by
  unfold zOut at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · assumption

/-- Retirement takes precedence: if the copy retires at `e`, the outcome is `bev e (curT … e)`. -/
theorem zOut_of_retT_some {τ r e : ℕ} (h : retT E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ r τ = some e) :
    zOut E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ τ r = .bev e (curT E thr0 D Bt (cstar r τ) e) := by
  unfold zOut; rw [h]

/-- A copy that never retires has P0065's eviction outcome on the forced run's data. -/
theorem zOut_of_retT_none {τ r : ℕ} (h : retT E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ r τ = none) :
    zOut E thr0 θ R K D Lv Bt lev s L rh y T cstar ωs φ τ r =
      match evict E thr0 (Cz E thr0 θ R K D Lv Bt lev s L rh y cstar ωs φ r τ) θ R K D Lv Bt lev T cstar ωs φ r τ with
      | some e => .cov e
      | none => .bad := by
  unfold zOut; rw [h]

end Pool.P0183
