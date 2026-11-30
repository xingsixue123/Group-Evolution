import Pool.P0156.ZRun
import Pool.P0070.Relabel
import Pool.P0178.ThreadLay
import Pool.P0163.SlotLaw

/-!
# Observation-driven threaded processes: the in-law step for any per-unit draw (P0166's C4′, law part)

P0166 (merged roadmap) runs Design Z on **units** of `B_min` rounds, with one slot draw per round. A unit's update
then reads a VECTOR of observed slot contents. Here the draw of a unit is an element of any finite type `Y`, laid out
by a rule `lay a V : Y → O` into an observation `o : O` (e.g. `Y = Fin B → Fin s`, `O = Fin B → Option ι`). The
update of P0156's generic process reads the draw only through `o` (`oUpd`).

* `oUpd`, `obsStep`, `gRun_succ_obs`, `gRun_congr_y`: one unit given the observation; causality in the draws.
* `trStep`, `tr0`, `extD`, `run_trStep`, `traj`: the trajectory up to `T` is a P0070 `run`.
* `Relab μ layA layB`: some permutation of the draws preserves their weight and maps one layout to the other.
* **`law_traj`**: layouts related by `Relab` at every unit and member set give trajectories with the same law.
* `FitsPath`, `gRun_eq_of_agree`, **`law_fits`**: the same for uncapped layouts on paths where every member set
  fits, given capped versions related by `Relab`.
-/

namespace Pool.P0178

open Finset Pool.P0095 Pool.P0065 Pool.P0052 Pool.P0156

section Law

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E : ι → ℕ) (thr0 : ι → ℕ) (θ : ℝ)
  (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) {σ Y O : Type*}
  (U : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → σ → O → (ι → ℝ) × σ) (aux0 : σ)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool)

/-- An observation-driven update: the unit's draw enters only through the observation `lay a (members) (y a)`. -/
def oUpd (lay : ℕ → Finset ι → Y → O) (y : ℕ → Y) :
    ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → σ → (ι → ℝ) × σ :=
  fun a sp est aux => U a sp est aux (lay a (members D Lv sp) (y a))

/-- One unit of the generic process, given the observation `o`. -/
noncomputable def obsStep (a : ℕ) (st : GSt ι σ) (o : O) : GSt ι σ :=
  ⟨fun r => if Bt r ∣ a + 1 then
      mergeUpTo E (gStep a (U a (startPools E thr0 D Lv Bt ωs a st.pools) st.est st.aux o).1 st.est) θ R K (φ r) a
        (lev r a) (startPools E thr0 D Lv Bt ωs a st.pools r)
    else startPools E thr0 D Lv Bt ωs a st.pools r,
   gStep a (U a (startPools E thr0 D Lv Bt ωs a st.pools) st.est st.aux o).1 st.est,
   (U a (startPools E thr0 D Lv Bt ωs a st.pools) st.est st.aux o).2⟩

theorem gRun_succ_obs (lay : ℕ → Finset ι → Y → O) (y : ℕ → Y) (a : ℕ) :
    gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay y) aux0 ωs φ (a + 1) =
      obsStep E thr0 θ R K D Lv Bt lev U ωs φ a (gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay y) aux0 ωs φ a)
        (lay a (members D Lv (startPools E thr0 D Lv Bt ωs a
          (gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay y) aux0 ωs φ a).pools)) (y a)) := rfl

/-- **Causality in the draws.** The state at unit `a` reads only the draws of units `< a`. -/
theorem gRun_congr_y (lay : ℕ → Finset ι → Y → O) {y y' : ℕ → Y} : ∀ a, (∀ v < a, y v = y' v) →
    gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay y) aux0 ωs φ a =
      gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay y') aux0 ωs φ a := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro h
    rw [gRun_succ_obs, gRun_succ_obs, ih (fun v hv => h v (by omega)), h a (by omega)]

/-- The trajectory step: keep the history up to `u`, append the state at `u + 1`. -/
noncomputable def trStep (lay : ℕ → Finset ι → Y → O) (u : ℕ) (tr : ℕ → GSt ι σ) (yv : Y) : ℕ → GSt ι σ :=
  fun a => if a ≤ u then tr a else
    obsStep E thr0 θ R K D Lv Bt lev U ωs φ u (tr u)
      (lay u (members D Lv (startPools E thr0 D Lv Bt ωs u (tr u).pools)) yv)

/-- The initial trajectory. -/
def tr0 : ℕ → GSt ι σ := fun _ => ⟨fun _ _ => ∅, fun _ _ => 0, aux0⟩

/-- Draws of the first `t` units, extended by a default draw. -/
def extD [Inhabited Y] {t : ℕ} (ω : Fin t → Y) : ℕ → Y := fun u => if h : u < t then ω ⟨u, h⟩ else default

theorem extD_init [Inhabited Y] {u : ℕ} (ω : Fin (u + 1) → Y) : ∀ v < u, extD (Fin.init ω) v = extD ω v := by
  intro v hv
  simp only [extD, dif_pos hv, dif_pos (show v < u + 1 by omega)]
  rfl

theorem extD_last [Inhabited Y] {u : ℕ} (ω : Fin (u + 1) → Y) : extD ω u = ω (Fin.last u) := by
  simp [extD, Fin.last]

/-- **The trajectory is a P0070 `run`.** -/
theorem run_trStep [Inhabited Y] (lay : ℕ → Finset ι → Y → O) : ∀ (T : ℕ) (ω : Fin T → Y) (a : ℕ),
    Pool.P0070.run (trStep E thr0 θ R K D Lv Bt lev U ωs φ lay) (tr0 aux0) T ω a =
      gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay (extD ω)) aux0 ωs φ (min a T)
  | 0, ω, a => by simp only [Pool.P0070.run, Nat.min_zero]; rfl
  | T + 1, ω, a => by
    have hc : ∀ b ≤ T, gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay (extD (Fin.init ω))) aux0 ωs φ b =
        gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay (extD ω)) aux0 ωs φ b := fun b hb =>
      gRun_congr_y E thr0 θ R K D Lv Bt lev U aux0 ωs φ lay b (fun v hv => extD_init ω v (by omega))
    simp only [Pool.P0070.run, trStep]
    split_ifs with ha
    · rw [run_trStep lay T (Fin.init ω) a, hc _ (by omega)]
      congr 1; omega
    · rw [run_trStep lay T (Fin.init ω) T, Nat.min_self, hc T le_rfl, show min a (T + 1) = T + 1 by omega,
        gRun_succ_obs, extD_last]

/-- The trajectory of a run up to `T` (frozen after `T`). -/
noncomputable def traj (lay : ℕ → Finset ι → Y → O) (T : ℕ) (y : ℕ → Y) : ℕ → GSt ι σ :=
  fun a => gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay y) aux0 ωs φ (min a T)

/-- **Relabeling compatibility**: a weight-preserving permutation of the draws maps layout `layA` to `layB`. -/
def Relab (μ : Y → ℝ) (layA layB : Y → O) : Prop :=
  ∃ τ : Equiv.Perm Y, (∀ y, μ (τ y) = μ y) ∧ ∀ y, layA (τ y) = layB y

/-- **Same law for relabeling-compatible layouts.** If at every unit and member set the layouts are related by a
weight-preserving permutation of the draws, every function of the trajectory up to `T` has the same expectation
under i.i.d. draws with weight `μ`. -/
theorem law_traj [Fintype Y] [Inhabited Y] (μ : Y → ℝ) (layA layB : ℕ → Finset ι → Y → O)
    (hc : ∀ a V, Relab μ (layA a V) (layB a V)) (T : ℕ) (f : (ℕ → GSt ι σ) → ℝ) :
    ∑ ω : Fin T → Y, Pool.P0070.wR μ ω * f (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ layB T (extD ω)) =
      ∑ ω : Fin T → Y, Pool.P0070.wR μ ω * f (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ layA T (extD ω)) := by
  have hrun : ∀ (lay : ℕ → Finset ι → Y → O) (ω : Fin T → Y),
      Pool.P0070.run (trStep E thr0 θ R K D Lv Bt lev U ωs φ lay) (tr0 aux0) T ω =
        traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ lay T (extD ω) := fun lay ω => by
    funext a; exact run_trStep E thr0 θ R K D Lv Bt lev U aux0 ωs φ lay T ω a
  simp only [← hrun]
  choose τ hτμ hτ using fun (p : ℕ × Finset ι) => hc p.1 p.2
  refine Pool.P0070.sum_run_eq μ _ _ (tr0 aux0)
    (fun u tr => τ (u, members D Lv (startPools E thr0 D Lv Bt ωs u (tr u).pools))) ?_ (fun _ _ _ => hτμ _ _) T f
  intro u tr yv
  funext a
  simp only [trStep]
  split_ifs
  · rfl
  · rw [hτ (u, members D Lv (startPools E thr0 D Lv Bt ωs u (tr u).pools)) yv]

/-- The start-pool members of the run with layout `lay` at unit `u`. -/
noncomputable def VG (lay : ℕ → Finset ι → Y → O) (y : ℕ → Y) (u : ℕ) : Finset ι :=
  members D Lv (startPools E thr0 D Lv Bt ωs u (gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay y) aux0 ωs φ u).pools)

/-- Every member set of the run before `T` fits. -/
def FitsPath (fits : ℕ → Finset ι → Prop) (lay : ℕ → Finset ι → Y → O) (T : ℕ) (y : ℕ → Y) : Prop :=
  ∀ u < T, fits u (VG E thr0 θ R K D Lv Bt lev U aux0 ωs φ lay y u)

/-- **Agreement on fitting member sets.** If two layouts agree on member sets that fit and the run fits before `a`,
the runs coincide at `a`. -/
theorem gRun_eq_of_agree (fits : ℕ → Finset ι → Prop) (lay lay' : ℕ → Finset ι → Y → O)
    (hag : ∀ u V, fits u V → lay u V = lay' u V) (y : ℕ → Y) : ∀ a,
    (∀ u < a, fits u (VG E thr0 θ R K D Lv Bt lev U aux0 ωs φ lay y u)) →
    gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay y) aux0 ωs φ a =
      gRun E thr0 θ R K D Lv Bt lev (oUpd D Lv U lay' y) aux0 ωs φ a := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro h
    have ih' := ih (fun u hu => h u (by omega))
    have ha := h a (by omega)
    rw [gRun_succ_obs, gRun_succ_obs, ← ih']
    unfold VG at ha
    rw [hag a _ ha]

theorem fitsPath_iff (fits : ℕ → Finset ι → Prop) (occ occ' : ℕ → Finset ι → Y → O)
    (hag : ∀ u V, fits u V → occ u V = occ' u V) (T : ℕ) (y : ℕ → Y) :
    FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ T y ↔
      FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ' T y := by
  constructor
  · intro h u hu
    have hpre : ∀ v < u, fits v (VG E thr0 θ R K D Lv Bt lev U aux0 ωs φ occ y v) := fun v hv => h v (by omega)
    have := h u hu
    unfold VG at this ⊢
    rwa [gRun_eq_of_agree E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ occ' hag y u hpre] at this
  · intro h u hu
    have hag' : ∀ u V, fits u V → occ' u V = occ u V := fun u V hf => (hag u V hf).symm
    have hpre : ∀ v < u, fits v (VG E thr0 θ R K D Lv Bt lev U aux0 ωs φ occ' y v) := fun v hv => h v (by omega)
    have := h u hu
    unfold VG at this ⊢
    rwa [gRun_eq_of_agree E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ' occ hag' y u hpre] at this

/-- On a fits path, the trajectories of agreeing rules coincide. -/
theorem traj_eq_of_fits (fits : ℕ → Finset ι → Prop) (occ occ' : ℕ → Finset ι → Y → O)
    (hag : ∀ u V, fits u V → occ u V = occ' u V) (T : ℕ) (y : ℕ → Y)
    (hf : FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ T y) :
    traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ occ T y = traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ occ' T y := by
  funext a
  unfold traj
  exact gRun_eq_of_agree E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ occ' hag y _
    (fun u hu => hf u (by omega))

open Classical in
/-- **The in-law step for uncapped rules.** `occA, occB` are multi-compatible (e.g. capped) rules that agree with the
uncapped rules `occA', occB'` on fitting member sets. Then for every trajectory event `G`, `P(fits path ∧ G)` is the
same for `occA'` and `occB'` under i.i.d. uniform slots. -/
theorem law_fits [Fintype Y] [Inhabited Y] (μ : Y → ℝ) (fits : ℕ → Finset ι → Prop) (occA occB occA' occB' : ℕ → Finset ι → Y → O)
    (hc : ∀ a V, Relab μ (occA a V) (occB a V))
    (hA : ∀ u V, fits u V → occA u V = occA' u V) (hB : ∀ u V, fits u V → occB u V = occB' u V)
    (T : ℕ) (G : (ℕ → GSt ι σ) → Prop) :
    ∑ ω : Fin T → Y, Pool.P0070.wR μ ω *
        (if FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occB' T (extD ω) ∧
            G (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ occB' T (extD ω)) then 1 else 0) =
      ∑ ω : Fin T → Y, Pool.P0070.wR μ ω *
        (if FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occA' T (extD ω) ∧
            G (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ occA' T (extD ω)) then 1 else 0) := by
  -- the fits path is a property of the trajectory: the members at `u < T` are read from `traj u`
  set F : (ℕ → GSt ι σ) → Prop := fun tr =>
    ∀ u < T, fits u (members D Lv (startPools E thr0 D Lv Bt ωs u (tr u).pools)) with hF
  have hFtraj : ∀ (occ : ℕ → Finset ι → Y → O) (y : ℕ → Y),
      F (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ occ T y) ↔
        FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ T y := by
    intro occ y
    simp only [hF, traj, FitsPath, VG]
    constructor
    · intro h u hu; have := h u hu; rwa [Nat.min_eq_left hu.le] at this
    · intro h u hu; rw [Nat.min_eq_left hu.le]; exact h u hu
  set f : (ℕ → GSt ι σ) → ℝ := fun tr => if F tr ∧ G tr then 1 else 0 with hfdef
  have hlaw := law_traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ μ occA occB hc T f
  have hconv : ∀ (occ occ' : ℕ → Finset ι → Y → O), (∀ u V, fits u V → occ u V = occ' u V) →
      ∀ ω : Fin T → Y, f (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ occ T (extD ω)) =
        (if FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ' T (extD ω) ∧
            G (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ occ' T (extD ω)) then 1 else 0) := by
    intro occ occ' hag ω
    simp only [hfdef]
    by_cases hfit : FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ T (extD ω)
    · rw [traj_eq_of_fits E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ occ' hag T (extD ω) hfit]
      exact if_congr (and_congr (hFtraj occ' (extD ω)) Iff.rfl) rfl rfl
    · have h1 : ¬ (F (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ occ T (extD ω)) ∧
          G (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ occ T (extD ω))) := fun h => hfit ((hFtraj occ _).1 h.1)
      have h2 : ¬ (FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ' T (extD ω) ∧
          G (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ occ' T (extD ω))) := fun h =>
        hfit ((fitsPath_iff E thr0 θ R K D Lv Bt lev U aux0 ωs φ fits occ occ' hag T (extD ω)).2 h.1)
      rw [if_neg h1, if_neg h2]
  simp only [hconv occA occA' hA, hconv occB occB' hB] at hlaw
  exact hlaw

end Law

section Vec

variable {ι : Type*} {s B : ℕ}

/-- The observation of a unit of `B` rounds: the content of each round's slot. -/
def vecLay (occ : Finset ι → Fin s → Option ι) (V : Finset ι) (v : Fin B → Fin s) : Fin B → Option ι :=
  fun r => occ V (v r)

/-- The weight of a unit's slot vector under i.i.d. uniform slots. -/
noncomputable def μV (s B : ℕ) (_v : Fin B → Fin s) : ℝ := (1 / (s : ℝ)) ^ B

/-- **Multi-compatible slot layouts give relabeling-compatible unit observations**: the slot permutation of P0163's
`exists_perm_m`, applied to every round, preserves the uniform weight. -/
theorem relab_vec (occA occB : Finset ι → Fin s → Option ι) (V : Finset ι)
    (h : Pool.P0163.MCompat (occA V) (occB V)) :
    Relab (μV s B) (vecLay occA V) (vecLay occB V) := by
  obtain ⟨τ, hτ⟩ := Pool.P0163.exists_perm_m (occA V) (occB V) h
  refine ⟨Equiv.piCongrRight (fun _ => τ), fun _ => rfl, fun v => ?_⟩
  funext r
  simp only [vecLay, Equiv.piCongrRight_apply]
  exact hτ (v r)

scoped instance instInhabitedVec (s B : ℕ) [NeZero s] : Inhabited (Fin B → Fin s) := ⟨fun _ => 0⟩

end Vec

section ZVLaw

open Pool.P0178

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E : ι → ℕ) (thr0 : ι → ℕ) (θ : ℝ)
  (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) {σ : Type*} (s B : ℕ)
  (U : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → σ → (Fin B → Option ι) → (ι → ℝ) × σ) (aux0 : σ)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (m : ℕ → ι → ℕ)

open Classical in
/-- **The in-law step for units of `B` rounds with thread-dependent slot counts, uncapped.** For any update reading a
unit's observation vector, the entry-order and copy-last multiplicity layouts give the same probability to every
trajectory event `G` intersected with "the members fit at every unit before `T`", under i.i.d. uniform slots in every
round. -/
theorem law_vec_sort_last [NeZero s] (c : ι) (T : ℕ) (G : (ℕ → GSt ι σ) → Prop) :
    ∑ ω : Fin T → Fin B → Fin s, Pool.P0070.wR (μV s B) ω *
        (if FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ (MFits s m) (fun a => vecLay (mSort s m a)) T (extD ω) ∧
            G (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ (fun a => vecLay (mSort s m a)) T (extD ω))
          then 1 else 0) =
      ∑ ω : Fin T → Fin B → Fin s, Pool.P0070.wR (μV s B) ω *
        (if FitsPath E thr0 θ R K D Lv Bt lev U aux0 ωs φ (MFits s m) (fun a => vecLay (mLast s m c a)) T (extD ω) ∧
            G (traj E thr0 θ R K D Lv Bt lev U aux0 ωs φ (fun a => vecLay (mLast s m c a)) T (extD ω))
          then 1 else 0) :=
  law_fits E thr0 θ R K D Lv Bt lev U aux0 ωs φ (μV s B) (MFits s m)
    (fun a => vecLay (capM s m (mLast s m c) a)) (fun a => vecLay (capM s m (mSort s m) a))
    (fun a => vecLay (mLast s m c a)) (fun a => vecLay (mSort s m a))
    (fun a V => relab_vec _ _ V (fun o => (mcompat_cap s m c a V o).symm))
    (fun a V hV => by funext v r; simp only [vecLay, capM, if_pos hV])
    (fun a V hV => by funext v r; simp only [vecLay, capM, if_pos hV]) T G

end ZVLaw

end Pool.P0178
