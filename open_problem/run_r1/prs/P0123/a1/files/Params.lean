import Pool.P0116.Regret
import Pool.P0123.Pad
import Pool.P0079.Params

/-!
# Concrete parameters for the threaded machine, and its regret bound `Bnd n T`

All parameters are functions of `(n, T)`, with `k = ⌊log₂ T⌋ + 1` and `NE = 2^k > T` units (one day each):
`D = k − ⌊log₂ n⌋ + 1` threads with dyadic epochs `2^{D−1−j}` (so `NE / B₀ ≤ n`), `Lv = R = k + 2`,
`K = 4R·(⌊log₂(D·Lv+1)⌋ + 2)` filter iterations, filter probability `q = 1/(4K·D·(k+1))`, P0079-style
`kk`, `M0`, `S`, sample bound `s0 = ⌈2 log(NE·D+1)⌉ + 1`, sampling probability `1/n`, Hedge rate `η = √(n/NE)`,
grid `δ = 1/NE`. Copies `Cpy n T = Fin (NE·D·n)` (`c = a·D·n + j·n + i`).

* Side conditions: `hyp` (P0113's regime), `btHyp`, `Bt_ratio`, `cstarT`/`cstar_E`/`cstar_thr`/`cstar_arm`
  (comparator copies), `card_entering` (`n` copies per unit and thread), `hq_cond`, `opp_half`
  (`(1−q)^{K·D(2k+2)} ≥ 1/2`), `hρS_cond`.
* `machT n T`: P0104's machine with these parameters. **`regretT`**: its regret over `T` days is at most the
  explicit `Bnd n T` on every loss sequence (P0116's `regret_le` after `regret_pad`).
-/

open Finset Real Pool.P0001 Pool.P0015 Pool.P0030 Pool.P0042 Pool.P0052 Pool.P0065 Pool.P0104 Pool.P0113 Pool.P0116


namespace Pool.P0123

/-! ### Parameters as functions of `(n, T)` -/

/-- `2^k > T`. -/
def kT (T : ℕ) : ℕ := Nat.log 2 T + 1
/-- Number of units: a power of two `> T`. -/
def NEf (T : ℕ) : ℕ := 2 ^ kT T
/-- Threads: `2^{D-1} = NE / 2^{log₂ n}`. -/
def Df (n T : ℕ) : ℕ := kT T - Nat.log 2 n + 1
/-- Dyadic epoch lengths. -/
def Btf (n T : ℕ) (j : ℕ) : ℕ := 2 ^ (Df n T - 1 - j)
def Lvf (T : ℕ) : ℕ := kT T + 2
def Rf (T : ℕ) : ℕ := kT T + 2
def m2f (n T : ℕ) : ℕ := Nat.log 2 (Df n T * Lvf T + 1) + 2
def Kf (n T : ℕ) : ℕ := 4 * Rf T * m2f n T
noncomputable def qf (n T : ℕ) : ℝ := 1 / (4 * Kf n T * Df n T * (kT T + 1))
def Nf (n T : ℕ) : ℕ := NEf T * (Df n T * n)
noncomputable def kkf (n T : ℕ) : ℕ :=
  ⌈((Rf T + 4) * log (Nf n T + 1) + log (2 * Rf T)) / qf n T⌉₊
noncomputable def M0f (n T : ℕ) : ℝ :=
  16 * Rf T + 4 * Rf T * kkf n T + 96 * Rf T * log (Nf n T + 1)
noncomputable def s0f (n T : ℕ) : ℕ := ⌈2 * log (NEf T * Df n T + 1)⌉₊ + 1
noncomputable def Sf (n T : ℕ) : ℕ := ⌈M0f n T⌉₊ + s0f n T
noncomputable def Nsf (n T : ℕ) : ℕ :=
  Df n T * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T) + Df n T * s0f n T
noncomputable def ηf (n T : ℕ) : ℝ := Real.sqrt (n / NEf T)
noncomputable def δf (T : ℕ) : ℝ := 1 / NEf T
noncomputable def MMf (n T : ℕ) : ℕ := ⌈(NEf T : ℝ) * (ηf n T * 1 / δf T + 1 / 2)⌉₊

/-- Copies: `c = a·(D n) + j·n + i` (entry unit `a`, thread `j`, arm `i`). -/
abbrev Cpy (n T : ℕ) := Fin (Nf n T)

/-- The concrete parameters. -/
noncomputable def prmT (n T : ℕ) [NeZero n] : Prm n (Cpy n T) where
  E c := c.val / (Df n T * n)
  thr0 c := c.val / n % Df n T
  arm c := ⟨c.val % n, Nat.mod_lt _ (NeZero.pos n)⟩
  D := Df n T
  Lv := Lvf T
  Bt := Btf n T
  lev := Pool.P0085.levTh (kT T) (Btf n T)
  θ := 1
  R := Rf T
  K := Kf n T
  Lf := kT T
  L := kT T
  η := ηf n T
  δ := δf T
  Ns := Nsf n T
  TT := NEf T
  NN := NEf T
  MM := MMf n T

section Facts

variable {n T : ℕ}

theorem T_lt_NE (T : ℕ) : T < NEf T := Nat.lt_pow_succ_log_self (by norm_num) T

theorem log_n_lt (hn : 1 ≤ n) (hnT : n ≤ T) : Nat.log 2 n < kT T := by
  unfold kT; have := Nat.log_mono_right (b := 2) hnT; omega

theorem Df_ge (hn : 1 ≤ n) (hnT : n ≤ T) : 2 ≤ Df n T := by
  unfold Df; have := log_n_lt hn hnT; omega

theorem Df_sub (hn : 1 ≤ n) (hnT : n ≤ T) : Df n T - 1 = kT T - Nat.log 2 n := by
  unfold Df; have := log_n_lt hn hnT; omega

theorem NE_pos (T : ℕ) : 0 < NEf T := pow_pos two_pos _

theorem Nf_pos [NeZero n] (hn : 1 ≤ n) (hnT : n ≤ T) : 0 < Nf n T :=
  Nat.mul_pos (NE_pos T) (Nat.mul_pos (by have := Df_ge hn hnT; omega) (NeZero.pos n))

theorem Bt0_eq (hn : 1 ≤ n) (hnT : n ≤ T) : Btf n T 0 = 2 ^ (kT T - Nat.log 2 n) := by
  unfold Btf; rw [Nat.sub_zero, Df_sub hn hnT]

theorem Bt0_dvd (hn : 1 ≤ n) (hnT : n ≤ T) : Btf n T 0 ∣ NEf T := by
  rw [Bt0_eq hn hnT]; exact pow_dvd_pow 2 (Nat.sub_le _ _)

theorem NE_div_Bt0 (hn : 1 ≤ n) (hnT : n ≤ T) : (NEf T : ℝ) / Btf n T 0 ≤ n := by
  rw [Bt0_eq hn hnT, NEf]
  have hle : Nat.log 2 n ≤ kT T := (log_n_lt hn hnT).le
  have : (2 : ℝ) ^ kT T = 2 ^ (kT T - Nat.log 2 n) * 2 ^ Nat.log 2 n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  push_cast
  rw [this, mul_div_cancel_left₀ _ (by positivity)]
  exact_mod_cast Nat.pow_log_le_self 2 (by omega)

theorem btHyp (hn : 1 ≤ n) (hnT : n ≤ T) : BtHyp (Df n T) (Btf n T) where
  hD := by have := Df_ge hn hnT; omega
  pos r := pow_pos two_pos _
  dvd r hr := pow_dvd_pow 2 (by omega)
  last := by unfold Btf; rw [show Df n T - 1 - (Df n T - 1) = 0 by omega, pow_zero]

theorem Bt_ratio (hn : 1 ≤ n) (hnT : n ≤ T) (j : ℕ) (hj : j + 1 < Df n T) :
    (Btf n T j : ℝ) ≤ 2 * Btf n T (j + 1) := by
  unfold Btf
  have : Df n T - 1 - j = (Df n T - 1 - (j + 1)) + 1 := by omega
  rw [this, pow_succ]; push_cast; linarith

end Facts

section Hyps

variable {n T : ℕ} [NeZero n]

theorem hyp (hn : 1 ≤ n) (hnT : n ≤ T) : Hyp (prmT n T) (NEf T) where
  hD := by show 0 < Df n T; have := Df_ge hn hnT; omega
  hLv := by show 0 < Lvf T; unfold Lvf; omega
  hlev r a := by
    show Pool.P0085.levTh (kT T) (Btf n T) r a + 1 < Lvf T
    have := Pool.P0062.levPR_le (kT T) ((a + 1) / Btf n T r - 1)
    unfold Pool.P0085.levTh Lvf; omega
  hL := le_rfl
  hTT := le_rfl
  hNN := le_rfl
  hMM := Nat.le_ceil _
  hη := Real.sqrt_nonneg _
  hδ := by show 0 < 1 / (NEf T : ℝ); have := NE_pos T; positivity

theorem hEN (hn : 1 ≤ n) (hnT : n ≤ T) (c : Cpy n T) : (prmT n T).E c < NEf T := by
  show c.val / (Df n T * n) < NEf T
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (by have := Df_ge hn hnT; omega) (NeZero.pos n))]
  exact c.2

/-- The comparator copies. -/
def cstarT (n T : ℕ) [NeZero n] (hpos : 0 < Nf n T) (i : Fin n) (j a : ℕ) : Cpy n T :=
  ⟨(a * (Df n T * n) + j * n + i) % Nf n T, Nat.mod_lt _ hpos⟩

theorem cstar_val (hn : 1 ≤ n) (hnT : n ≤ T) (hpos : 0 < Nf n T) (i : Fin n) {j a : ℕ} (hj : j < Df n T)
    (ha : a < NEf T) : (cstarT n T hpos i j a).val = a * (Df n T * n) + j * n + i := by
  unfold cstarT
  simp only
  apply Nat.mod_eq_of_lt
  have h1 : j * n + i < Df n T * n := by
    have := i.2
    calc j * n + i < j * n + n := by omega
      _ = (j + 1) * n := by ring
      _ ≤ Df n T * n := Nat.mul_le_mul_right _ hj
  calc a * (Df n T * n) + j * n + i < a * (Df n T * n) + Df n T * n := by omega
    _ = (a + 1) * (Df n T * n) := by ring
    _ ≤ NEf T * (Df n T * n) := Nat.mul_le_mul_right _ ha

end Hyps

section Hyps2

variable {n T : ℕ} [NeZero n]

theorem cstar_E (hn : 1 ≤ n) (hnT : n ≤ T) (hpos : 0 < Nf n T) (i : Fin n) {j a : ℕ} (hj : j < Df n T)
    (ha : a < NEf T) : (prmT n T).E (cstarT n T hpos i j a) = a := by
  show (cstarT n T hpos i j a).val / (Df n T * n) = a
  rw [cstar_val hn hnT hpos i hj ha]
  have h1 : j * n + i < Df n T * n := by
    have := i.2
    calc j * n + i < j * n + n := by omega
      _ = (j + 1) * n := by ring
      _ ≤ Df n T * n := Nat.mul_le_mul_right _ hj
  have hpos' : 0 < Df n T * n := Nat.mul_pos (by have := Df_ge hn hnT; omega) (NeZero.pos n)
  rw [add_assoc, Nat.mul_comm a, Nat.mul_add_div hpos', Nat.div_eq_of_lt h1, add_zero]

theorem cstar_thr (hn : 1 ≤ n) (hnT : n ≤ T) (hpos : 0 < Nf n T) (i : Fin n) {j a : ℕ} (hj : j < Df n T)
    (ha : a < NEf T) : (prmT n T).thr0 (cstarT n T hpos i j a) = j := by
  show (cstarT n T hpos i j a).val / n % Df n T = j
  rw [cstar_val hn hnT hpos i hj ha]
  have hnp := NeZero.pos n
  have : (a * (Df n T * n) + j * n + i) / n = a * Df n T + j := by
    rw [show a * (Df n T * n) + j * n + i = i + n * (a * Df n T + j) by ring,
      Nat.add_mul_div_left _ _ hnp, Nat.div_eq_of_lt i.2, zero_add]
  rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem cstar_arm (hn : 1 ≤ n) (hnT : n ≤ T) (hpos : 0 < Nf n T) (i : Fin n) {j a : ℕ} (hj : j < Df n T)
    (ha : a < NEf T) : (prmT n T).arm (cstarT n T hpos i j a) = i := by
  apply Fin.ext
  show (cstarT n T hpos i j a).val % n = i
  rw [cstar_val hn hnT hpos i hj ha]
  rw [show a * (Df n T * n) + j * n + i = i + n * (a * Df n T + j) by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt i.2]

/-- Exactly `n` copies enter each (unit, thread). -/
theorem card_entering (hn : 1 ≤ n) (hnT : n ≤ T) {a r : ℕ} (ha : a < NEf T) (hr : r < Df n T) :
    (Finset.univ.filter fun c : Cpy n T => (prmT n T).E c = a ∧ (prmT n T).thr0 c = r).card = n := by
  have hpos := Nf_pos hn hnT
  have hset : (Finset.univ.filter fun c : Cpy n T => (prmT n T).E c = a ∧ (prmT n T).thr0 c = r) =
      (Finset.univ : Finset (Fin n)).image (fun i => cstarT n T hpos i r a) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨c.val % n, Nat.mod_lt _ (NeZero.pos n)⟩, Fin.ext ?_⟩
      rw [cstar_val hn hnT hpos _ hr ha]
      change c.val / (Df n T * n) = a at h1
      change c.val / n % Df n T = r at h2
      have hnp := NeZero.pos n
      have e1 := Nat.div_add_mod c.val n
      have e2 := Nat.div_add_mod (c.val / n) (Df n T)
      have e3 : c.val / n / Df n T = a := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm n]; exact h1
      simp only
      rw [e3, h2] at e2
      nlinarith [e1, e2]
    · rintro ⟨i, rfl⟩
      exact ⟨cstar_E hn hnT hpos i hr ha, cstar_thr hn hnT hpos i hr ha⟩
  rw [hset, Finset.card_image_of_injective _ (fun i i' h => by
    have := congrArg (fun c => (prmT n T).arm c) h
    simp only [cstar_arm hn hnT hpos _ hr ha] at this
    exact this), Finset.card_univ, Fintype.card_fin]

end Hyps2

section Side

variable {n T : ℕ}

theorem m2_ge (n T : ℕ) : 2 ≤ m2f n T := by unfold m2f; omega

theorem Kf_ge (n T : ℕ) : 8 * Rf T ≤ Kf n T := by
  unfold Kf; have := m2_ge n T; nlinarith

theorem qf_pos (hn : 1 ≤ n) (hnT : n ≤ T) : 0 < qf n T := by
  unfold qf
  have h1 : (0 : ℝ) < Kf n T := by have := Kf_ge n T; unfold Rf at this; exact_mod_cast (by omega : 0 < Kf n T)
  have h2 : (0 : ℝ) < Df n T := by have := Df_ge hn hnT; exact_mod_cast (by omega : 0 < Df n T)
  positivity

theorem qf_le (hn : 1 ≤ n) (hnT : n ≤ T) : qf n T * (4 * Kf n T * Df n T * (kT T + 1)) = 1 := by
  unfold qf
  have h1 : (0 : ℝ) < Kf n T := by have := Kf_ge n T; unfold Rf at this; exact_mod_cast (by omega : 0 < Kf n T)
  have h2 : (0 : ℝ) < Df n T := by have := Df_ge hn hnT; exact_mod_cast (by omega : 0 < Df n T)
  field_simp

theorem bigM (hn : 1 ≤ n) (hnT : n ≤ T) :
    128 * (Rf T : ℝ) ≤ 4 * Kf n T * Df n T * (kT T + 1) := by
  have hK : (8 * Rf T : ℝ) ≤ Kf n T := by exact_mod_cast Kf_ge n T
  have hD : (2 : ℝ) ≤ Df n T := by exact_mod_cast Df_ge hn hnT
  have hk : (2 : ℝ) ≤ kT T + 1 := by
    unfold kT; push_cast; linarith [(Nat.cast_nonneg (Nat.log 2 T) : (0:ℝ) ≤ _)]
  have hR : (0 : ℝ) ≤ Rf T := Nat.cast_nonneg _
  have h1 : (16 * Rf T : ℝ) ≤ Kf n T * Df n T := by nlinarith
  have h2 : (32 * Rf T : ℝ) ≤ Kf n T * Df n T * (kT T + 1) := by nlinarith
  linarith

theorem hq_cond (hn : 1 ≤ n) (hnT : n ≤ T) : qf n T * (Real.exp 1 - 1) ≤ 1 / (32 * Rf T) := by
  have hq := qf_le hn hnT
  have hq0 := qf_pos hn hnT
  have hM := bigM hn hnT
  have hR : (1 : ℝ) ≤ Rf T := by unfold Rf; push_cast; linarith
  have he : Real.exp 1 - 1 ≤ 2 := by have := Real.exp_one_lt_d9; linarith
  set M : ℝ := 4 * Kf n T * Df n T * (kT T + 1) with hMdef
  have hMpos : 0 < M := by linarith
  have hqM : qf n T = 1 / M := by rw [eq_div_iff hMpos.ne']; exact hq
  rw [hqM]
  calc 1 / M * (Real.exp 1 - 1) ≤ 1 / M * 2 := by gcongr
    _ = 2 / M := by ring
    _ ≤ 2 / (128 * Rf T) := by gcongr
    _ ≤ 1 / (32 * Rf T) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem qf_lt_one (hn : 1 ≤ n) (hnT : n ≤ T) : qf n T < 1 := by
  have hq := qf_le hn hnT
  have hq0 := qf_pos hn hnT
  have hM := bigM hn hnT
  have hR : (1 : ℝ) ≤ Rf T := by unfold Rf; push_cast; linarith
  set M : ℝ := 4 * Kf n T * Df n T * (kT T + 1) with hMdef
  have hMpos : 1 < M := by linarith
  by_contra hc
  push Not at hc
  have : M ≤ qf n T * M := le_mul_of_one_le_left (by linarith) hc
  linarith

/-- The opportunity factor: `(1 - q)^{K·D(2k + NE/2^k + 1)} ≥ 1/2`. -/
theorem opp_half (hn : 1 ≤ n) (hnT : n ≤ T) :
    1 / 2 ≤ (1 - qf n T) ^ (Kf n T * (Df n T * (2 * kT T + NEf T / 2 ^ kT T + 1))) := by
  have hNE : NEf T / 2 ^ kT T = 1 := by unfold NEf; exact Nat.div_self (pow_pos two_pos _)
  rw [hNE]
  refine Pool.P0079.one_sub_pow_ge_half (qf_pos hn hnT).le (qf_lt_one hn hnT).le ?_
  have hq := qf_le hn hnT
  push_cast
  nlinarith [qf_pos hn hnT]

/-- The merge shrink condition `(1 - 1/(4R))^K (S + s0 + D·Lv·S) ≤ S`. -/
theorem hρS_cond (n T : ℕ) :
    (1 - 1 / (4 * Rf T : ℝ)) ^ Kf n T * (Sf n T + (s0f n T + Df n T * Lvf T * Sf n T)) ≤ Sf n T := by
  have hR : 1 ≤ Rf T := by unfold Rf; omega
  have hRpos : (0 : ℝ) < Rf T := by exact_mod_cast (by omega : 0 < Rf T)
  set x : ℝ := 1 - 1 / (4 * Rf T)
  have hR1 : (1 : ℝ) ≤ Rf T := by exact_mod_cast hR
  have hx0 : 0 ≤ x := by
    have h1 : 1 / (4 * Rf T : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    simp only [x]; linarith
  have hhalf := Pool.P0079.rho_half hR
  -- x^K = (x^{4R})^{m2} ≤ (1/2)^{m2}
  have hK : x ^ Kf n T = (x ^ (4 * Rf T)) ^ m2f n T := by unfold Kf; rw [← pow_mul]
  have hx4 : x ^ (4 * Rf T) ≤ 1 / 2 := by linarith
  have hpow : x ^ Kf n T ≤ (1 / 2) ^ m2f n T := by
    rw [hK]; exact pow_le_pow_left₀ (pow_nonneg hx0 _) hx4 _
  -- 2^{m2} ≥ 2 (D Lv + 1)
  have hm2 : 2 * (Df n T * Lvf T + 2) ≤ 2 ^ m2f n T := by
    unfold m2f
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Df n T * Lvf T + 1)
    rw [pow_succ] at this
    rw [pow_add]
    set y := 2 ^ Nat.log 2 (Df n T * Lvf T + 1)
    norm_num
    omega
  have hs0 : s0f n T ≤ Sf n T := by unfold Sf; omega
  have hS : (0 : ℝ) ≤ Sf n T := Nat.cast_nonneg _
  have hsum : (Sf n T : ℝ) + (s0f n T + Df n T * Lvf T * Sf n T) ≤ 2 ^ m2f n T * Sf n T / 2 := by
    have h1 : ((s0f n T : ℕ) : ℝ) ≤ Sf n T := by exact_mod_cast hs0
    have h2 : (2 * (Df n T * Lvf T + 2) : ℝ) ≤ 2 ^ m2f n T := by exact_mod_cast hm2
    nlinarith
  calc x ^ Kf n T * (Sf n T + (s0f n T + Df n T * Lvf T * Sf n T))
      ≤ (1 / 2) ^ m2f n T * (2 ^ m2f n T * Sf n T / 2) := by
        apply mul_le_mul hpow hsum (by positivity) (by positivity)
    _ = Sf n T / 2 := by
        rw [div_pow, one_pow]; field_simp
    _ ≤ Sf n T := by linarith

end Side

section Inst

variable {n T : ℕ} [NeZero n]

theorem ps_mem (hn : 1 ≤ n) : 0 ≤ (1 / n : ℝ) ∧ (1 / n : ℝ) ≤ 1 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩

/-- The concrete machine for `(n, T)`: P0104's machine with the parameters `prmT n T`, sampling probability `1/n`
and filter probability `qf n T`. -/
noncomputable def machT (n T : ℕ) [NeZero n] (hn : 1 ≤ n) (hnT : n ≤ T) : Pool.P0064.QCoinAlg n (Nsf n T) :=
  mach (prmT n T) (ps := 1 / n) (q := qf n T) (ps_mem hn) ⟨(qf_pos hn hnT).le, (qf_lt_one hn hnT).le⟩

/-- The explicit bound (P0104/P0113 machine, `regret_le` instantiated). -/
noncomputable def Bnd (n T : ℕ) : ℝ :=
  1 + ((1 + Rf T * ((2 * kT T + 1) * (Real.log (Fintype.card (Pool.P0089.Spec (Cpy n T) (kT T))) +
      2 * (δf T / 2) * NEf T) / ηf n T)) * (NEf T / Btf n T 0) + ηf n T / 2 * NEf T +
    ((1 + Rf T * ((2 * kT T + 1) * (Real.log (Fintype.card (Pool.P0089.Spec (Cpy n T) (kT T))) +
      2 * (δf T / 2) * NEf T) / ηf n T)) * 2 + 1) *
      ((Df n T * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T + 1) : ℝ) /
          ((1 / n) * (1 - qf n T) ^ (Kf n T * (Df n T * (2 * kT T + NEf T / 2 ^ kT T + 1)))) +
        Df n T * NEf T * (NEf T * Df n T * Real.exp (Real.exp 1 - 2 - s0f n T) +
          NEf T * Df n T * (kT T + 1) * Kf n T *
            Pool.P0042.delta (Fintype.card (Cpy n T)) (qf n T) (Rf T) (kkf n T) (M0f n T)))) +
  NEf T * (NEf T * Df n T * Real.exp (Real.exp 1 - 2 - s0f n T) + NEf T * Df n T * (kT T + 1) * Kf n T *
    Pool.P0042.delta (Fintype.card (Cpy n T)) (qf n T) (Rf T) (kkf n T) (M0f n T))

/-- **Regret of the concrete threaded machine over `T` days**: at most `Bnd n T` on every loss sequence. -/
theorem regretT (hn : 1 ≤ n) (hnT : n ≤ T) (ℓ : LossSeq n) : (machT n T hn hnT).toQ.regret ℓ T ≤ Bnd n T := by
  have hpos := Nf_pos hn hnT
  haveI : Nonempty (Cpy n T) := ⟨⟨0, hpos⟩⟩
  have hD := Df_ge hn hnT
  rw [regret_pad (machT n T hn hnT) ℓ (show T ≤ NEf T + 1 by have := T_lt_NE T; omega)]
  have hR1 : 1 ≤ Rf T := by unfold Rf; omega
  have hlog : 0 ≤ Real.log ((Nf n T : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (Nf n T) : (0:ℝ) ≤ _)])
  have hRr : (0 : ℝ) ≤ Rf T := Nat.cast_nonneg _
  have hkk : (0 : ℝ) ≤ kkf n T := Nat.cast_nonneg _
  exact regret_le (p := prmT n T) (NE := NEf T) (hyp hn hnT) (hEN hn hnT) (btHyp hn hnT) (Lsch := kT T) rfl
    le_rfl le_rfl (Bt0_dvd hn hnT) (cstarT n T hpos)
    (fun i j a hj _ ha => cstar_E hn hnT hpos i (by have : (prmT n T).D = Df n T := rfl; show j < Df n T; omega) ha)
    (fun i j a hj _ ha => cstar_thr hn hnT hpos i (by have : (prmT n T).D = Df n T := rfl; show j < Df n T; omega) ha)
    (fun i j a hj _ ha => cstar_arm hn hnT hpos i (by have : (prmT n T).D = Df n T := rfl; show j < Df n T; omega) ha)
    2 (by norm_num) (fun j hj => Bt_ratio hn hnT j hj)
    (by have h1 : (1 : ℝ) ≤ n := (by exact_mod_cast hn); positivity) (ps_mem hn).2 (qf_pos hn hnT).le
    (qf_lt_one hn hnT)
    (fun c d h => Nat.div_le_div_right (Fin.le_def.1 h)) (by show (0 : ℝ) ≤ 1; norm_num) hR1
    (by show 0 < Real.sqrt ((n : ℝ) / NEf T)
        have : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
        have : (0 : ℝ) < NEf T := by exact_mod_cast NE_pos T
        positivity)
    (by show ((NEf T : ℕ) : ℝ) ≤ 2 ^ (Rf T - 1) * 1
        unfold NEf Rf; rw [mul_one]; push_cast
        exact pow_le_pow_right₀ (by norm_num) (by omega))
    (M0f n T) (kkf n T)
    (by show (16 * (Rf T : ℕ) : ℝ) ≤ M0f n T; unfold M0f; push_cast; nlinarith)
    (by show (4 * (Rf T : ℕ) * (kkf n T : ℕ) : ℝ) ≤ M0f n T; unfold M0f; push_cast; nlinarith)
    (hq_cond hn hnT) (s0f n T) (Real.exp (Real.exp 1 - 2 - s0f n T))
    (fun a r ha hr => by
      have h := Pool.P0063.sample_tail_le (ps_mem hn)
        (Finset.univ.filter fun c : Cpy n T => (prmT n T).E c = a ∧ (prmT n T).thr0 c = r) (s0f n T)
      refine h.trans (le_of_eq ?_)
      rw [card_entering hn hnT ha hr]
      congr 1
      have : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
      field_simp
      ring)
    (Sf n T) (by unfold Sf; push_cast; linarith [Nat.le_ceil (M0f n T)])
    (hρS_cond n T) le_rfl (pad ℓ T)

end Inst

end Pool.P0123

