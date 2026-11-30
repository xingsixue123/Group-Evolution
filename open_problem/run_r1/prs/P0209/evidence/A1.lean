-- evidence: other Ev.window_unsat
import Pool.P0209.ProbeD

open Pool.P0194

/-- Whenever some copy enters after the horizon `T` (`T < E x`), the window hypotheses `hEb` and `hbT` of
`Pool.P0209.probe_totalD_le` (together with `hout`, stated with `rateD`) cannot all hold, for any choice of `b`. -/
theorem Ev.window_unsat {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : Pool.P0001.LossSeq n)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool) (ω : ℕ → RC P) (T : ℕ) (x0 : ι) (hx0 : T < P.E x0) :
    ¬ ∃ b : ι → ℕ, (∀ x, P.E x ≤ b x) ∧ (∀ x, b x ≤ T) ∧
      (∀ x u, u < T → (u < P.E x ∨ b x ≤ u) → Pool.P0209.rateD P ℓ ωs φ ω u x = 0) := by
  rintro ⟨b, hEb, hbT, -⟩
  have := hEb x0; have := hbT x0; omega
