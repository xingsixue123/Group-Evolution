import Pool.P0164.ZCount
import Pool.P0082.Tests

namespace Pool.P0164.Tests

open Pool.P0065 Pool.P0082 Pool.P0095 Pool.P0156 Pool.P0164

open Pool.P0065 Pool.P0082 in
/-- **Joint positive control for `count_bad_Z`** on P0119's test instance, for every retirement rule `rh`: a
satisfiability check of the hypotheses only (in this regime the bound is not below `D·NE`). -/
example (θ : ℝ) (R K Lt S : ℕ) (L : ℕ → Fin 2 → ℝ) (rh : ℕ → Fin 2 → (ℕ → ℝ) → Bool) :=
  count_bad_Z (ι := Fin 2) (NE := 2) (Lt := Lt) (fun i => i.val) (fun _ => 0) θ R K 1 2 (fun _ => 1)
    (fun _ _ => 0) 1 L rh
    ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (by norm_num) (fun _ _ => by norm_num)
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun j a _ _ ha => by simp [Nat.mod_eq_of_lt ha])
    (fun j a hj _ _ => show 0 = j by omega)
    (fun _ => (1 : ℝ) / 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (((1 : ℝ) / 2) ^ Fintype.card (SlotC 2 1 Lt K × Fin 2)) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
    (fun j a h => Pool.P0082.Tests.piS_half_ge _ _) S

variable {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ)
  (lev : ℕ → ℕ → ℕ) (s : ℕ) (L : ℕ → ι → ℝ)

/-- With retirement disabled, the good event is P0119's `GoodA` for P0095's process. -/
example (T S : ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (y : ℕ → Fin s) :
    GoodAZ E thr0 θ R K D Lv Bt lev s L (fun _ _ _ => false) T S ωs φ y ↔
      Pool.P0119.GoodA E thr0 θ R K D Lv Bt lev s L T S ωs φ y := by
  unfold GoodAZ Pool.P0119.GoodA VstZ Pool.P0111.Vst
  simp only [(zRun_noRetire E thr0 θ R K D Lv Bt lev s L (occSort s) y ωs φ _).1]

/-- The retirement update reads the layout only through the observed slot content. -/
example (rh : ℕ → ι → (ℕ → ℝ) → Bool) (occ : Finset ι → Fin s → Option ι) (y : ℕ → Fin s) (a : ℕ)
    (sp : ℕ → ℕ → Finset ι) (est : ι → ℕ → ℝ) (ret : Finset ι) :
    zUpd D Lv s L occ y rh a sp est ret = zUpdO D Lv s L rh a sp est ret (occ (members D Lv sp) (y a)) :=
  zUpd_eq D Lv s L rh occ y a sp est ret

end Pool.P0164.Tests
