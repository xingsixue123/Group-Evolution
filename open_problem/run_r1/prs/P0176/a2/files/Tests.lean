import Pool.P0176.DZProc

namespace Pool.P0176.Tests

open Pool.P0095 Pool.P0065 Pool.P0156 Pool.P0176

/-- Importance weighting: a round of thread `0` (rate `1/2`) observing copy `0` with loss `1` adds `2`. -/
example : dzIncO 1 1 0 (fun _ => (1 : ℝ) / 2) (fun _ _ => (1 : ℝ)) 0 (∅ : Finset (Fin 2))
    (fun _ => some (0, 0)) 0 = 2 := by
  simp [dzIncO, dzC]

/-- A copy that is not observed gains nothing. -/
example : dzIncO 1 1 0 (fun _ => (1 : ℝ) / 2) (fun _ _ => (1 : ℝ)) 0 (∅ : Finset (Fin 2))
    (fun _ => some (0, 0)) 1 = 0 := by
  simp [dzIncO, dzC]

/-- A retired copy gains the fake increment `Bm` whatever is observed. -/
example (o : Fin 1 → Option (Fin 1 × Fin 2)) : dzIncO 1 1 5 (fun _ => (1 : ℝ) / 2) (fun _ _ => (1 : ℝ)) 0
    ({0} : Finset (Fin 2)) o 0 = 5 := by
  simp [dzIncO]

/-- Permuting a thread's slots does not change the round weights. -/
example (τ : (j : Fin 2) → Equiv.Perm (Fin 3)) (r : RT 2 (fun _ => 3)) :
    wRT (fun _ => 3) (fun j => if j = 0 then (1 : ℝ) / 4 else 1 / 8) (1 / 4) (permRT (fun _ => 3) τ r) =
      wRT (fun _ => 3) (fun j => if j = 0 then (1 : ℝ) / 4 else 1 / 8) (1 / 4) r :=
  wRT_perm _ _ _ τ r

/-- The capped entry-order and copy-last layouts of a thread are compatible (P0111's `compat_cap`). -/
example (c : Fin 3) (V : Finset (Fin 3)) :
    Pool.P0070.Compat (capLay (fun _ : Fin 2 => 2) (lastLay (fun _ => 2) c) 1 V)
      (capLay (fun _ : Fin 2 => 2) (sortLay (fun _ => 2)) 1 V) :=
  Pool.P0111.compat_cap 2 c V

/-- **Negative control for the role of `NoOverflowD` in `law_sort_last_DZ`.** In a thread with ONE slot and two
members `{0, 1}`, the (uncapped) layout in the order of `ι` observes copy `0`, while copy `0` placed last observes
copy `1`. When a thread overflows the two layouts observe different copies, so the transfer is only claimed on
{no thread overflows}. -/
example : sortLay (fun _ : Fin 1 => 1) 0 ({0, 1} : Finset (Fin 2)) 0 = some 0 ∧
    lastLay (fun _ : Fin 1 => 1) (0 : Fin 2) 0 ({0, 1} : Finset (Fin 2)) 0 = some 1 := by
  have h0 : ({0, 1} : Finset (Fin 2)).sort (· ≤ ·) = [0, 1] := by
    rw [Finset.sort_insert (· ≤ ·) (fun b _ => Fin.zero_le b) (by decide), Finset.sort_singleton]
  have h1 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  exact ⟨by simp [sortLay, occSort, h0], by simp [lastLay, occLast, h1]⟩

/-- In that overflowing thread the capped layouts (used inside `law_sort_last_DZ`'s proof) observe nothing. -/
example : capLay (fun _ : Fin 1 => 1) (sortLay (fun _ => 1)) 0 ({0, 1} : Finset (Fin 2)) 0 = none ∧
    capLay (fun _ : Fin 1 => 1) (lastLay (fun _ => 1) (0 : Fin 2)) 0 ({0, 1} : Finset (Fin 2)) 0 = none := by
  have hc : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  exact ⟨by simp [capLay, Pool.P0111.capOcc, hc], by simp [capLay, Pool.P0111.capOcc, hc]⟩

section Instances

variable {ι : Type} [LinearOrder ι] [Fintype ι] {D : ℕ} (Lv : ℕ) (sl : Fin D → ℕ) (B : ℕ) (Bm : ℝ) (xr : Fin D → ℝ)
  (ℓr : ℕ → ι → ℝ) (rh : ℕ → ι → (ℕ → ℝ) → Bool) (E thr0 : ι → ℕ) (θ : ℝ) (R K : ℕ) (Bt : ℕ → ℕ)
  (lev : ℕ → ℕ → ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool)

/-- `law_sort_last_DZ` instantiated (any copy `c`, horizon `T`, event `G`, weights `x_j`, `w0`). -/
example (w0 : ℝ) (c : ι) (T : ℕ) (G : (ℕ → GSt ι (Finset ι)) → Prop) :=
  law_sort_last_DZ Lv sl B Bm xr ℓr rh E thr0 θ R K Bt lev ωs φ w0 c T G

/-- `dz_forced_erase` instantiated, for a copy that is not sampled. -/
example (z : ℕ → Fin B → RT D sl) (c : ι) (hc : ωs c = false) (a : ℕ) :=
  dz_forced_erase Lv sl B Bm xr ℓr rh E thr0 θ R K Bt lev z hc φ a

/-- `dz_free_eq` instantiated, for a copy that is not sampled. -/
example (z : ℕ → Fin B → RT D sl) (c : ι) (hc : ωs c = false) (a : ℕ) :=
  dz_free_eq Lv sl B Bm xr ℓr rh E thr0 θ R K Bt lev z hc φ a

end Instances

/-- **Joint positive control for `prob_members_large_DZ`**: every hypothesis is discharged on a concrete instance
(`ι = Fin 2`, `E c = c`, `thr0 ≡ 0`, one thread `D = 1` with one slot, `B = 1` round per unit, `Bm = 1`, rate
`x = xmin = 1`, zero losses, `Lv = 2`, `Bt ≡ 1`, `lev ≡ 0`, `NE = 2`, `Lt = 0`, `θ = 106`, `R = 1`, `K = 20`,
`M0 = S = 16`, `kk = 0`, `ps = 1`, `p = 0`, `s0 = 2`, `δs = 0`), for every retirement rule and every unit coins. So
the hypothesis list inherited from P0156 is jointly satisfiable for this process. -/
example (rh : ℕ → Fin 2 → (ℕ → ℝ) → Bool) (z : ℕ → Fin 1 → RT 1 (fun _ => 1)) :=
  prob_members_large_DZ (ι := Fin 2) (D := 1) 2 (fun _ => 1) 1 1 (fun _ => 1) (fun _ _ => 0) rh (fun c => c.val)
    (fun _ => 0) 106 1 20 (fun _ => 1) (fun _ _ => 0) (NE := 2) (Lt := 0) 16 0 (sortLay (fun _ => 1)) z
    (ps := 1) (p := 0) ⟨by norm_num, le_rfl⟩ le_rfl (by norm_num) (fun a b h => by simpa using h)
    ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (by norm_num) (fun _ _ => by norm_num)
    (xmin := 1) one_pos (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ => le_rfl) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 le_rfl (by norm_num) (by norm_num)

end Pool.P0176.Tests
