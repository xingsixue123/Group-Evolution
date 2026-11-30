-- evidence: other Ev.hyps_force_interval_regret
import Pool.P0186.RunMix

/-! Under `run_bound_mix`'s hypotheses `hL`, `hIX`, `hg`, every SAMPLED comparator copy `cstar j a` that is present in
the actual start pools on `[s, s')` (`PresA`) forces the learner to be within `α + Γ + Σ V` of the comparator's loss `g`
on `[s, s')`. `PresA` includes retired copies that linger in the pools until a merge (P0156), which the learner no
longer plays, so this is an interval-regret requirement against `g`, not a concentration event. -/

open Finset Pool.P0186

theorem Ev.hyps_force_interval_regret {ι : Type*} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ}
    {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
    {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
    {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {T : ℕ} (cstar : ℕ → ℕ → ι)
    (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ) (A V : ℕ → ℝ) {α Γ : ℝ}
    (hg : ∀ j a u, j < D → Bt j ∣ a → a < T → ℓ u (cstar j a) = g u)
    (hL : ∀ f s s', s ≤ s' → PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cI u f + α + ∑ u ∈ Ico s s', V u)
    (hIX : ∀ f s s', s ≤ s' → PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', cI u f ≤ ∑ u ∈ Ico s s', ℓ u f + Γ)
    {j a s s' : ℕ} (hj : j < D) (hd : Bt j ∣ a) (ha : a < T) (hss : s ≤ s')
    (hP : PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ (cstar j a) s s') :
    ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', g u + α + Γ + ∑ u ∈ Ico s s', V u := by
  have h1 := hL _ s s' hss hP
  have h2 := hIX _ s s' hss hP
  have h3 : ∑ u ∈ Ico s s', ℓ u (cstar j a) = ∑ u ∈ Ico s s', g u :=
    Finset.sum_congr rfl fun u _ => hg j a u hj hd ha
  linarith
