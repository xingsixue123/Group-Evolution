import Pool.P0239.ProbeCap
import Pool.P0228.Tests

/-! Tests for the lifetime cap. -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0203 Pool.P0223.Tests

namespace Pool.P0239.Tests

/-- **Why the cap is needed (the charge of P0228's `restD` per copy does not shrink with the rate).** For a rate
`0 < x ≤ 1` and any variance proxy `V ≥ 0`, the range part of a P0158 width with range `max 1 (1/x)` (the range
`rmax1` of a copy that stays at rate `x`) times the rate is at least `2L`: `x·widV(V, max 1 (1/x), L) ≥ 2L`. So in
P0228's `restD` (end rate × `MOfW`, `MOfW ≥ widV(…, rmax1 (rS x), L)`) every copy that stays in its entry thread is
charged at least `2L`, whatever its rate. -/
theorem rate_times_width_ge {x V L : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hV : 0 ≤ V) (hL : 0 ≤ L) :
    2 * L ≤ x * Pool.P0158.widV V (max 1 (1 / x)) L := by
  unfold Pool.P0158.widV
  have h1 : max 1 (1 / x) = 1 / x := max_eq_right (by rw [le_div_iff₀ hx0]; linarith)
  rw [h1]
  have h2 : 0 ≤ x * (2 * Real.sqrt (V * L)) := by positivity
  have h3 : x * (2 * (1 / x) * L) = 2 * L := by field_simp
  nlinarith

/-- **The cap is strictly better on a short window.** One round of window (`a = 0`, `b = 1`), rate `1`, gap `1`,
checks every `Bmin = 4` rounds with `M = 0`: the capped bound is `1·min 4 1 = 1` (and the left side is `1`), while
P0209's uncapped end term is `1·(0 + 4) = 4`. -/
theorem cap_example :
    ∑ t ∈ Ico 0 1, (fun _ => (1 : ℝ)) t * (fun _ => (1 : ℝ)) t ≤
      (fun _ => (1 : ℝ)) (1 - 1) * min ((0 : ℝ) + (4 : ℕ)) ((1 - 0 : ℕ) : ℝ) +
        ∑ t ∈ Ico (0 + 1) 1, ((fun _ => (1 : ℝ)) t - (fun _ => (1 : ℝ)) (t - 1)) *
          max 0 (-Pool.P0154.isum (fun _ => (1 : ℝ)) 0 t) :=
  member_rate_le_cap (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) 0 1 4 (by norm_num) (by norm_num) 0 le_rfl
    (fun _ => zero_le_one) (fun _ _ _ => le_rfl) (fun m h1 h2 _ => by omega)

theorem cap_example_values : min ((0 : ℝ) + (4 : ℕ)) ((1 - 0 : ℕ) : ℝ) = 1 ∧ ((0 : ℝ) + (4 : ℕ)) = 4 := by
  norm_num

/-- **Joint satisfiability of `slot_expect_cap`** on P0223's one-copy instance `parΛ` (P0228's test instance), every
parameter hypothesis discharged; same hypotheses as P0228's `slot_expect`. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) (T : ℕ) (hT : 1 ≤ T)
    (r : Fin 1 → ℕ → ℝ) :=
  slot_expect_cap parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc₀
    Pool.P0228.Tests.isLaw_parΛ (by norm_num) T hT (L := 1) one_pos (by norm_num) layOK_parΛ (fun _ => by norm_num)
    (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num) (fun _ _ => by norm_num)
    (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl le_rfl r

/-! ### The counting half on `parΛ`: fits on every run, a nonempty window, `sum_window_le` and `capped_end_le` -/

/-- Every run of `parΛ` fits (one copy, one slot per thread), so the fit hypothesis of `sum_window_le` and
`capped_end_le` holds on every path and at every horizon. -/
theorem fits_parΛ (ℓ : LossSeq 2) (ω : ℕ → RC parΛ) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (t : ℕ) :
    Pool.P0176.Fits parΛ.Lv parΛ.sl (sp parΛ ℓ ω (fun _ => true) φ t) := fun j =>
  (Finset.card_le_univ _).trans (by simp)

/-- The sampled copy is active at round `0` on every run of `parΛ`. -/
theorem active0_parΛ (ℓ : LossSeq 2) (ω : ℕ → RC parΛ) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ active parΛ ℓ ω (fun _ => true) φ 0 := by
  simp [active, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
    Pool.P0065.newAtT, Pool.P0095.members, Pool.P0065.canonT]
  exact ⟨0, by norm_num, by simp⟩

/-- **The window is nonempty**: for every horizon `T ≥ 1` and every run, the copy's active window `[E 0, bOf 0)` has
length at least `1`. -/
theorem window_pos (ℓ : LossSeq 2) (ω : ℕ → RC parΛ) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (T : ℕ)
    (hT : 1 ≤ T) :
    1 ≤ Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T 0 -
      parΛ.E 0 := by
  have hE : parΛ.E 0 = 0 := rfl
  have hw := Pool.P0223.win_facts parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num)
    ω T 0 (by rw [hE]; omega)
  have := ((hw.2.2 0 (by omega)).1 (active0_parΛ ℓ ω φ)).2
  rw [hE]; omega

/-- **`sum_window_le` instantiated** on `parΛ` (fit hypothesis discharged by `fits_parΛ`): the windows of the copies
entering before `T` have total length `≤ T·Σ_j sl_j = T`. -/
theorem sum_window_instance (ℓ : LossSeq 2) (ω : ℕ → RC parΛ) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool)
    (T : ℕ) :
    ∑ x ∈ univ.filter (fun x => parΛ.E x < T),
        ((Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x -
          parΛ.E x : ℕ) : ℝ) ≤ T * ∑ j : Fin parΛ.D, (parΛ.sl j : ℝ) :=
  sum_window_le parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T
    (fun t _ => fits_parΛ ℓ ω φ t)

/-- **`capped_end_le` instantiated** on `parΛ` with threshold `xf = 1` (above the copy's rate `1/2`): the capped end
terms are bounded by `0 + 1·T·Σ_j sl_j`. -/
theorem capped_end_instance (ℓ : LossSeq 2) (ω : ℕ → RC parΛ) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool)
    (T : ℕ) (L : ℝ) :
    ∑ x ∈ univ.filter (fun x => parΛ.E x < T),
        Pool.P0209.rateD parΛ ℓ (fun _ => true) φ ω
            (Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x - 1) x *
          min (Pool.P0223.MOfW parΛ L
              (Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x) x
              + parΛ.Bmin)
            ((Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x -
              parΛ.E x : ℕ) : ℝ) ≤
      ∑ x ∈ univ.filter (fun x => parΛ.E x < T),
          (if (1 : ℝ) < Pool.P0209.rateD parΛ ℓ (fun _ => true) φ ω
              (Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x - 1)
              x then
            Pool.P0209.rateD parΛ ℓ (fun _ => true) φ ω
                (Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x - 1)
                x *
              (Pool.P0223.MOfW parΛ L
                (Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x) x
                + parΛ.Bmin) else 0)
        + 1 * (T * ∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) :=
  capped_end_le parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T L 1 zero_le_one
    (fun _ => by norm_num) (fun t _ => fits_parΛ ℓ ω φ t)

end Pool.P0239.Tests
