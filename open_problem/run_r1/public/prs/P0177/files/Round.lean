import Pool.Prelude

/-!
# Rounding a distribution to multiples of `1/N`, with the remainder on a designated meta-arm

For P0166's component C8: ALG's Hedge distribution `p` over members ∪ {BASE} is rounded down to multiples of `1/N`
off a designated index `b` (the BASE meta-arm), which receives the missing mass. The rounded law `rnd` is realized by a
deterministic map from a uniform coin on `Fin N`, and the three errors of P0166 §1.2 are bounded.
-/

open Finset

namespace Pool.P0177

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integer count of index `i ≠ b`: `⌊N p_i⌋`. -/
noncomputable def cnt (p : ι → ℝ) (N : ℕ) (i : ι) : ℕ := ⌊(N : ℝ) * p i⌋₊

/-- Integer counts: `⌊N p_i⌋` off `b`, the remainder `N − Σ_{j ≠ b} ⌊N p_j⌋` at `b`. -/
noncomputable def kc (p : ι → ℝ) (N : ℕ) (b i : ι) : ℕ :=
  if i = b then N - ∑ j ∈ univ.erase b, cnt p N j else cnt p N i

/-- The rounded distribution `kc / N`. -/
noncomputable def rnd (p : ι → ℝ) (N : ℕ) (b i : ι) : ℝ := (kc p N b i : ℝ) / N

variable {p : ι → ℝ} {N : ℕ} (b : ι)

lemma cnt_le (hp : ∀ i, 0 ≤ p i) (i : ι) : (cnt p N i : ℝ) ≤ N * p i :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp i))

lemma lt_cnt_add_one (i : ι) : (N : ℝ) * p i < cnt p N i + 1 := Nat.lt_floor_add_one _

/-- The integer counts off `b` do not exceed `N`. -/
lemma sum_cnt_le (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∑ j ∈ univ.erase b, cnt p N j ≤ N := by
  have h : (∑ j ∈ univ.erase b, (cnt p N j : ℝ)) ≤ N := by
    calc ∑ j ∈ univ.erase b, (cnt p N j : ℝ) ≤ ∑ j ∈ univ.erase b, (N : ℝ) * p j :=
          Finset.sum_le_sum fun j _ => cnt_le hp j
      _ ≤ ∑ j, (N : ℝ) * p j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (hp j))
      _ = N := by rw [← Finset.mul_sum, hsum, mul_one]
  exact_mod_cast h

/-- The counts sum to `N`. -/
lemma sum_kc (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) : ∑ i, kc p N b i = N := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  have h1 : kc p N b b = N - ∑ j ∈ univ.erase b, cnt p N j := by simp [kc]
  have h2 : ∑ i ∈ univ.erase b, kc p N b i = ∑ j ∈ univ.erase b, cnt p N j :=
    Finset.sum_congr rfl fun i hi => by simp [kc, Finset.ne_of_mem_erase hi]
  rw [h1, h2]
  have := sum_cnt_le b hp hsum (N := N)
  omega

lemma rnd_nonneg (i : ι) : 0 ≤ rnd p N b i := by unfold rnd; positivity

lemma sum_rnd (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) : ∑ i, rnd p N b i = 1 := by
  unfold rnd
  rw [← Finset.sum_div]
  have : (∑ i, (kc p N b i : ℝ)) = N := by exact_mod_cast sum_kc b hp hsum
  rw [this, div_self (by exact_mod_cast hN.ne')]

/-- Off `b`, rounding goes down by less than `1/N`. -/
lemma rnd_le_off (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) {i : ι} (hi : i ≠ b) : rnd p N b i ≤ p i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold rnd kc; rw [if_neg hi, div_le_iff₀ hN']
  have := cnt_le hp i (N := N); linarith

lemma le_rnd_off (hN : 0 < N) {i : ι} (hi : i ≠ b) : p i ≤ rnd p N b i + 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold rnd kc; rw [if_neg hi, ← add_div, le_div_iff₀ hN']
  have := lt_cnt_add_one i (p := p) (N := N); linarith

/-- The rounded law equals `p` plus a nonnegative deficit `D` at `b` and minus pieces in `[0, 1/N)` elsewhere;
`rnd_b = p_b + Σ_{j ≠ b}(p_j − rnd_j)`. -/
lemma rnd_b_eq (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    rnd p N b b = p b + ∑ j ∈ univ.erase b, (p j - rnd p N b j) := by
  have h1 := sum_rnd b hN hp hsum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at h1 hsum
  rw [Finset.sum_sub_distrib]
  linarith

lemma le_rnd_b (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) : p b ≤ rnd p N b b := by
  rw [rnd_b_eq b hN hp hsum]
  have : 0 ≤ ∑ j ∈ univ.erase b, (p j - rnd p N b j) :=
    Finset.sum_nonneg fun j hj => by
      have := rnd_le_off b hN hp (Finset.ne_of_mem_erase hj); linarith
  linarith

/-- `p_i ≤ rnd_i + 1/N` for every index (at `b` even `p_b ≤ rnd_b`). -/
lemma le_rnd_add (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (i : ι) :
    p i ≤ rnd p N b i + 1 / N := by
  by_cases hi : i = b
  · subst hi
    have := le_rnd_b i hN hp hsum
    have : (0 : ℝ) ≤ 1 / N := by positivity
    linarith
  · exact le_rnd_off b hN hi

/-! ## The three errors (P0166 §1.2) -/

/-- **1. Played loss.** For losses in `[0, 1]`, `|⟨rnd − p, ℓ⟩| ≤ (|ι| − 1)/N`. -/
theorem played_loss (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    |∑ i, (rnd p N b i - p i) * ℓ i| ≤ (Fintype.card ι - 1 : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- ⟨rnd − p, ℓ⟩ = Σ_{j ≠ b} (p_j − rnd_j)(ℓ_b − ℓ_j)
  have hid : ∑ i, (rnd p N b i - p i) * ℓ i = ∑ j ∈ univ.erase b, (p j - rnd p N b j) * (ℓ b - ℓ j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), rnd_b_eq b hN hp hsum]
    have e : ∀ x ∈ univ.erase b, (rnd p N b x - p x) * ℓ x =
        (p x - rnd p N b x) * (ℓ b - ℓ x) - (p x - rnd p N b x) * ℓ b := fun x _ => by ring
    rw [Finset.sum_congr rfl e]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [hid]
  have hterm : ∀ j ∈ univ.erase b, |(p j - rnd p N b j) * (ℓ b - ℓ j)| ≤ 1 / N := by
    intro j hj
    have hjb := Finset.ne_of_mem_erase hj
    have h1 := rnd_le_off b hN hp hjb
    have h2 := le_rnd_off b hN hjb (p := p)
    rw [abs_mul]
    have ha : |p j - rnd p N b j| ≤ 1 / N := by rw [abs_le]; constructor <;> linarith
    have hb : |ℓ b - ℓ j| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hℓ0 b, hℓ0 j, hℓ1 b, hℓ1 j]
    calc |p j - rnd p N b j| * |ℓ b - ℓ j| ≤ 1 / N * 1 :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = 1 / N := mul_one _
  calc |∑ j ∈ univ.erase b, (p j - rnd p N b j) * (ℓ b - ℓ j)|
      ≤ ∑ j ∈ univ.erase b, |(p j - rnd p N b j) * (ℓ b - ℓ j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ univ.erase b, (1 / N : ℝ) := Finset.sum_le_sum hterm
    _ = (Fintype.card ι - 1 : ℝ) / N := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, nsmul_eq_mul]
      have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨b⟩
      rw [Nat.cast_sub this]; push_cast; ring

/-- **2. IX bias.** With IX estimates under the rounded law (`E ℓ̃_i = ℓ_i·rnd_i/(rnd_i + γ)`), the bias weighted by
the Hedge weights `p` is `Σ_i p_i ℓ_i γ/(rnd_i + γ) ≤ |ι|·(γ + 1/N)`. -/
theorem ix_bias (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i, p i * ℓ i * (γ / (rnd p N b i + γ)) ≤ Fintype.card ι * (γ + 1 / N) := by
  have hterm : ∀ i, p i * ℓ i * (γ / (rnd p N b i + γ)) ≤ γ + 1 / N := by
    intro i
    have hr := rnd_nonneg b i (p := p) (N := N)
    have hd : 0 < rnd p N b i + γ := by linarith
    have h1 := le_rnd_add b hN hp hsum i
    have hq : 0 ≤ γ / (rnd p N b i + γ) := by positivity
    have hq1 : γ / (rnd p N b i + γ) ≤ 1 := by rw [div_le_one hd]; linarith
    calc p i * ℓ i * (γ / (rnd p N b i + γ)) ≤ p i * (γ / (rnd p N b i + γ)) := by
          have := mul_le_mul_of_nonneg_left (hℓ1 i) (hp i)
          nlinarith [mul_le_mul_of_nonneg_right this hq]
      _ ≤ (rnd p N b i + 1 / N) * (γ / (rnd p N b i + γ)) := mul_le_mul_of_nonneg_right h1 hq
      _ = rnd p N b i * γ / (rnd p N b i + γ) + 1 / N * (γ / (rnd p N b i + γ)) := by ring
      _ ≤ γ + 1 / N := by
          have e1 : rnd p N b i * γ / (rnd p N b i + γ) ≤ γ := by
            rw [div_le_iff₀ hd]; nlinarith
          have e2 : 1 / N * (γ / (rnd p N b i + γ)) ≤ 1 / N := by
            have : (0 : ℝ) ≤ 1 / N := by positivity
            nlinarith
          linarith
  calc ∑ i, p i * ℓ i * (γ / (rnd p N b i + γ)) ≤ ∑ _i : ι, (γ + 1 / N) := Finset.sum_le_sum fun i _ => hterm i
    _ = Fintype.card ι * (γ + 1 / N) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **3. Second moment.** `E⟨p, ℓ̃²⟩ = Σ_i p_i ℓ_i² rnd_i/(rnd_i + γ)² ≤ |ι|·(1 + 1/(Nγ))`. -/
theorem second_moment (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i, p i * ℓ i ^ 2 * (rnd p N b i / (rnd p N b i + γ) ^ 2) ≤ Fintype.card ι * (1 + 1 / (N * γ)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ i, p i * ℓ i ^ 2 * (rnd p N b i / (rnd p N b i + γ) ^ 2) ≤ 1 + 1 / (N * γ) := by
    intro i
    set r := rnd p N b i
    have hr : 0 ≤ r := rnd_nonneg b i
    have hd : 0 < r + γ := by linarith
    have h1 : p i ≤ r + 1 / N := le_rnd_add b hN hp hsum i
    have hℓ2 : ℓ i ^ 2 ≤ 1 := by nlinarith [hℓ0 i, hℓ1 i]
    have hq : 0 ≤ r / (r + γ) ^ 2 := by positivity
    have hA : r / (r + γ) ≤ 1 := by rw [div_le_one hd]; linarith
    have hB : 1 / (r + γ) ≤ 1 / γ := one_div_le_one_div_of_le hγ (by linarith)
    calc p i * ℓ i ^ 2 * (r / (r + γ) ^ 2) ≤ p i * (r / (r + γ) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hℓ2 (hp i)
          nlinarith [mul_le_mul_of_nonneg_right this hq]
      _ ≤ (r + 1 / N) * (r / (r + γ) ^ 2) := mul_le_mul_of_nonneg_right h1 hq
      _ = (r / (r + γ)) * (r / (r + γ)) + (1 / N) * (r / (r + γ)) * (1 / (r + γ)) := by
          field_simp
      _ ≤ 1 * 1 + (1 / N) * 1 * (1 / γ) := by
          have hA0 : 0 ≤ r / (r + γ) := by positivity
          have hB0 : 0 ≤ 1 / (r + γ) := by positivity
          have hN0 : (0 : ℝ) ≤ 1 / N := by positivity
          gcongr
      _ = 1 + 1 / (N * γ) := by field_simp
  calc ∑ i, p i * ℓ i ^ 2 * (rnd p N b i / (rnd p N b i + γ) ^ 2) ≤ ∑ _i : ι, (1 + 1 / (N * γ)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = Fintype.card ι * (1 + 1 / (N * γ)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## Realization by a uniform coin on `Fin N` -/

/-- There is a deterministic map `Fin N → ι` whose fibres have the sizes `kc`; so a uniform coin on `Fin N` mapped
through it has law `rnd`. -/
theorem exists_draw (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∃ dr : Fin N → ι, ∀ i, (univ.filter fun c => dr c = i).card = kc p N b i := by
  have hcard : Fintype.card (Σ i : ι, Fin (kc p N b i)) = Fintype.card (Fin N) := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact sum_kc b hp hsum
  let e : Fin N ≃ Σ i : ι, Fin (kc p N b i) := (Fintype.equivOfCardEq hcard).symm
  refine ⟨fun c => (e c).1, fun i => ?_⟩
  have h : (univ.filter fun c : Fin N => (e c).1 = i) =
      (univ.filter fun x : Σ i : ι, Fin (kc p N b i) => x.1 = i).map e.symm.toEmbedding := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hc; exact ⟨e c, hc, by simp⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [h, Finset.card_map]
  have : (univ.filter fun x : Σ i : ι, Fin (kc p N b i) => x.1 = i) =
      (univ : Finset (Fin (kc p N b i))).map ⟨fun y => (⟨i, y⟩ : Σ i : ι, Fin (kc p N b i)),
        fun y y' h => by simpa using h⟩ := by
    ext ⟨j, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨y, rfl⟩
    · rintro ⟨y', h⟩; exact (congrArg Sigma.fst h).symm
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The law of the drawn index under a uniform coin is `rnd`: `Σ_c (1/N)·f(dr c) = Σ_i rnd_i·f i`. -/
theorem draw_law (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (dr : Fin N → ι)
    (hdr : ∀ i, (univ.filter fun c => dr c = i).card = kc p N b i) (f : ι → ℝ) :
    ∑ c : Fin N, (1 / (N : ℝ)) * f (dr c) = ∑ i, rnd p N b i * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := dr) (t := univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.1 hc).2]), Finset.sum_const, hdr i,
    nsmul_eq_mul, rnd]
  ring

end Pool.P0177
