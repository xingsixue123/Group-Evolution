import Pool.P0236.Run
import Pool.P0215.Tests

namespace Pool.P0236.Tests

open Pool.P0236 Pool.P0230 Pool.P0212 Pool.P0194 Pool.P0215.Tests

/-- The finite twin's state type is finite, with the explicit bound of `card_withTwin` (here `L = 0`, `S = 2`,
`KM = 1`, `G = 1`, `γ = 1`, `wE = 1/4`, `η = 1`, `ε = 1/8`). -/
example : Fintype.card (FS (Fin 1) 0 2 1 (1 * Imx 1 (1 / 8) 1 1 (1 / 4)) (1 * Bmx 1 1 (1 / 4))) ≤
    (1 + 1) * (1 * Imx 1 (1 / 8) 1 1 (1 / 4) + 1) *
      ((1 + 1) * ((1 * Bmx 1 1 (1 / 4) + 1) * (1 * Imx 1 (1 / 8) 1 1 (1 / 4) + 1)) ^ (0 + 1) + 1) ^ 2 := by
  simpa using card_withTwin parL 1 (1 / 8) 0 1 1 1 (1 / 4) 2 1

/-- **Full instance of `play_twin`** on P0215's test instance (`Lv = 2`, one copy), horizon `T = 1`, `L = 0`
(`T ≤ 2^L`), `S = 2` (every active set fits: at most one copy), `KM = 1`: every hypothesis is discharged, so the
finite twin plays what the self-rounding ALG plays at round 0. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC (PG parL 1 (1 / 8) 0 1 1 1 (1 / 4))) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 8) 0 1 1 1 (1 / 4)).K → Fin 1 → Bool) :
    play (withTwin parL 1 (1 / 8) 0 1 1 1 (1 / 4) 2 1) ℓ ω ωs φ 0 =
      play (PG parL 1 (1 / 8) 0 1 1 1 (1 / 4)) ℓ ω ωs φ 0 :=
  play_twin parL 1 (1 / 8) 0 1 1 1 (1 / 4) ℓ ω ωs φ hD_parL hLv_parL hlev_parL one_pos one_pos (by norm_num)
    (by norm_num) zero_le_one 1 (by norm_num) le_rfl
    (fun u _ => by
      have := Finset.card_le_univ (active (PG parL 1 (1 / 8) 0 1 1 1 (1 / 4)) ℓ ω ωs φ u)
      simp only [Fintype.card_fin] at this; omega) (by norm_num)

/-- **Multi-round instance of `play_twin`** (review A1/B1/C1): horizon `T = 3`, round `u = 2`, so both ALGs have
gone through up to two updates along the run (`upd_sim` is used at rounds 0 and 1). `L = 2` (`T ≤ 2^L`), `KM = 3`
(`T ≤ KM`), `S = 2` (one copy, so every active set fits). Every hypothesis is discharged for EVERY coin path. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4))) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4)).K → Fin 1 → Bool) :
    play (withTwin parL 1 (1 / 8) 2 1 1 1 (1 / 4) 2 3) ℓ ω ωs φ 2 =
      play (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4)) ℓ ω ωs φ 2 :=
  play_twin parL 1 (1 / 8) 2 1 1 1 (1 / 4) ℓ ω ωs φ hD_parL hLv_parL hlev_parL one_pos one_pos (by norm_num)
    (by norm_num) zero_le_one 3 (by norm_num) le_rfl
    (fun u _ => by
      have := Finset.card_le_univ (active (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4)) ℓ ω ωs φ u)
      simp only [Fintype.card_fin] at this; omega) (by norm_num)

/-- **Multi-round instance of `aPol_twin`**: the same instance, policy losses at round 2. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4))) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4)).K → Fin 1 → Bool) :
    aPol (withTwin parL 1 (1 / 8) 2 1 1 1 (1 / 4) 2 3) ℓ ωs φ ω 2 =
      aPol (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4)) ℓ ωs φ ω 2 :=
  aPol_twin parL 1 (1 / 8) 2 1 1 1 (1 / 4) ℓ ω ωs φ hD_parL hLv_parL hlev_parL one_pos one_pos (by norm_num)
    (by norm_num) zero_le_one 3 (by norm_num) le_rfl
    (fun u _ => by
      have := Finset.card_le_univ (active (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4)) ℓ ω ωs φ u)
      simp only [Fintype.card_fin] at this; omega) (by norm_num)

/-- Negative control: with no room (`S = 0`) the encoding drops every entry, so a nonempty set of present experts is
NOT recovered (`dec_enc` needs `|ent| ≤ S`). -/
theorem enc_drops (τ : TS (Fin 1)) (h : τ.ent.Nonempty) :
    (dec (enc (S := 0) (KM := 1) (L := 0) (KLM := 1) (CM := 1) τ)).ent ≠ τ.ent := by
  have hc : ¬ τ.ent.card ≤ 0 := by rw [Nat.le_zero, Finset.card_eq_zero]; exact h.ne_empty
  simp only [dec, enc, dif_neg hc, Finset.image_empty]
  exact h.ne_empty.symm

/-- Negative control: a copy that is not active has twin marginal 0, so the finite twin never draws it. -/
example (φ : FS (Fin 2) 0 2 1 1 1) (d : Fin 3) :
    drawOf 3 (pmargT 1 (1 / 8) 0 1 (dec φ) {0}) d ≠ some 1 :=
  fun h => by simpa using drawOf_mem 1 (1 / 8) 0 3 1 (dec φ) {0} d 1 h

end Pool.P0236.Tests
