import Pool.P0156.ZRun
import Pool.P0105.FOConc
import Pool.P0163.MultiSlot
import Pool.P0111.FOLaw

/-!
# The in-law step for slot-driven generic processes with multi-slot layouts (P0111 generalized; P0150's N1)

P0111 shows, for P0095's one-free-observation process, that the entry-order layout and the copy-last layout give
trajectories with the same law under i.i.d. uniform slots (one slot per member). Here:
* the process is P0156's generic `gRun`, with an update that depends on the slot draw only through the **observed
  content** `occ a V (y a)` (`sUpd`). P0156's retirement process `zUpd` has this form (`zUpd_eq_sUpd`);
* the layout rule may depend on the unit `a` (e.g. on the members' current threads), and an occupant may hold
  **several** slots (thread-dependent rates).

* `obsStepG`, `gRun_succ_obs`, `gRun_congr_y`: one unit given the observed content; causality in the slot draws.
* `trStepG`, `tr0G`, `run_trStepG`: the trajectory up to `T` is a P0070 `run`.
* **`traj_law_m`**: two layout rules that are multi-compatible (`MCompat`) at every unit and member set give
  trajectories with the same law: `E[f(trajectory_B)] = E[f(trajectory_A)]` for every `f`.
-/

namespace Pool.P0163

open Finset Pool.P0095 Pool.P0065 Pool.P0052 Pool.P0156 Pool.P0105

section Law

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E : ι → ℕ) (thr0 : ι → ℕ) (θ : ℝ)
  (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) {σ : Type*} (s : ℕ)
  (U : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → σ → Option ι → (ι → ℝ) × σ) (aux0 : σ)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool)

/-- A slot-driven update: the slot draw enters only through the observed content. -/
def sUpd (occ : ℕ → Finset ι → Fin s → Option ι) (y : ℕ → Fin s) :
    ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → σ → (ι → ℝ) × σ :=
  fun a sp est aux => U a sp est aux (occ a (members D Lv sp) (y a))

/-- One unit of the generic process, given the observed content `o`. -/
noncomputable def obsStepG (a : ℕ) (st : GSt ι σ) (o : Option ι) : GSt ι σ :=
  ⟨fun r => if Bt r ∣ a + 1 then
      mergeUpTo E (gStep a (U a (startPools E thr0 D Lv Bt ωs a st.pools) st.est st.aux o).1 st.est) θ R K (φ r) a
        (lev r a) (startPools E thr0 D Lv Bt ωs a st.pools r)
    else startPools E thr0 D Lv Bt ωs a st.pools r,
   gStep a (U a (startPools E thr0 D Lv Bt ωs a st.pools) st.est st.aux o).1 st.est,
   (U a (startPools E thr0 D Lv Bt ωs a st.pools) st.est st.aux o).2⟩

theorem gRun_succ_obs (occ : ℕ → Finset ι → Fin s → Option ι) (y : ℕ → Fin s) (a : ℕ) :
    gRun E thr0 θ R K D Lv Bt lev (sUpd D Lv s U occ y) aux0 ωs φ (a + 1) =
      obsStepG E thr0 θ R K D Lv Bt lev U ωs φ a (gRun E thr0 θ R K D Lv Bt lev (sUpd D Lv s U occ y) aux0 ωs φ a)
        (occ a (members D Lv (startPools E thr0 D Lv Bt ωs a
          (gRun E thr0 θ R K D Lv Bt lev (sUpd D Lv s U occ y) aux0 ωs φ a).pools)) (y a)) := rfl

/-- **Causality in the slot draws.** The state at unit `a` reads only the slots of units `< a`. -/
theorem gRun_congr_y (occ : ℕ → Finset ι → Fin s → Option ι) {y y' : ℕ → Fin s} : ∀ a, (∀ v < a, y v = y' v) →
    gRun E thr0 θ R K D Lv Bt lev (sUpd D Lv s U occ y) aux0 ωs φ a =
      gRun E thr0 θ R K D Lv Bt lev (sUpd D Lv s U occ y') aux0 ωs φ a := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro h
    rw [gRun_succ_obs, gRun_succ_obs, ih (fun v hv => h v (by omega)), h a (by omega)]

/-- The trajectory step: keep the history up to `u`, append the state at `u + 1`. -/
noncomputable def trStepG (occ : ℕ → Finset ι → Fin s → Option ι) (u : ℕ) (tr : ℕ → GSt ι σ) (yv : Fin s) :
    ℕ → GSt ι σ :=
  fun a => if a ≤ u then tr a else
    obsStepG E thr0 θ R K D Lv Bt lev U ωs φ u (tr u)
      (occ u (members D Lv (startPools E thr0 D Lv Bt ωs u (tr u).pools)) yv)

/-- The initial trajectory. -/
def tr0G : ℕ → GSt ι σ := fun _ => ⟨fun _ _ => ∅, fun _ _ => 0, aux0⟩

/-- **The trajectory is a P0070 `run`.** -/
theorem run_trStepG [NeZero s] (occ : ℕ → Finset ι → Fin s → Option ι) : ∀ (T : ℕ) (ω : Fin T → Fin s) (a : ℕ),
    Pool.P0070.run (trStepG E thr0 θ R K D Lv Bt lev s U ωs φ occ) (tr0G aux0) T ω a =
      gRun E thr0 θ R K D Lv Bt lev (sUpd D Lv s U occ (extY s ω)) aux0 ωs φ (min a T)
  | 0, ω, a => by simp only [Pool.P0070.run, Nat.min_zero]; rfl
  | T + 1, ω, a => by
    have hc : ∀ b ≤ T, gRun E thr0 θ R K D Lv Bt lev (sUpd D Lv s U occ (extY s (Fin.init ω))) aux0 ωs φ b =
        gRun E thr0 θ R K D Lv Bt lev (sUpd D Lv s U occ (extY s ω)) aux0 ωs φ b := fun b hb =>
      gRun_congr_y E thr0 θ R K D Lv Bt lev s U aux0 ωs φ occ b (fun v hv => extY_init s ω v (by omega))
    simp only [Pool.P0070.run, trStepG]
    split_ifs with ha
    · rw [run_trStepG occ T (Fin.init ω) a, hc _ (by omega)]
      congr 1; omega
    · rw [run_trStepG occ T (Fin.init ω) T, Nat.min_self, hc T le_rfl, show min a (T + 1) = T + 1 by omega,
        gRun_succ_obs, extY_last]

/-- **Same law for multi-compatible layout rules.** If at every unit `a` and member set `V` the two layouts are
multi-compatible, the trajectories up to `T` have the same law under i.i.d. uniform slots. -/
theorem traj_law_m (occA occB : ℕ → Finset ι → Fin s → Option ι) (hc : ∀ a V, MCompat (occA a V) (occB a V))
    (T : ℕ) (f : (ℕ → GSt ι σ) → ℝ) :
    ∑ ω : Fin T → Fin s, Pool.P0070.wR (fun _ => 1 / (s : ℝ)) ω *
        f (Pool.P0070.run (trStepG E thr0 θ R K D Lv Bt lev s U ωs φ occB) (tr0G aux0) T ω) =
      ∑ ω : Fin T → Fin s, Pool.P0070.wR (fun _ => 1 / (s : ℝ)) ω *
        f (Pool.P0070.run (trStepG E thr0 θ R K D Lv Bt lev s U ωs φ occA) (tr0G aux0) T ω) := by
  choose τ hτ using fun (p : ℕ × Finset ι) => exists_perm_m (occA p.1 p.2) (occB p.1 p.2) (hc p.1 p.2)
  refine Pool.P0070.sum_run_eq _ _ _ (tr0G aux0)
    (fun u tr => τ (u, members D Lv (startPools E thr0 D Lv Bt ωs u (tr u).pools))) ?_ (fun _ _ _ => rfl) T f
  intro u tr yv
  funext a
  simp only [trStepG]
  split_ifs
  · rfl
  · have h := hτ (u, members D Lv (startPools E thr0 D Lv Bt ωs u (tr u).pools)) yv
    simp only at h
    rw [h]

/-- The trajectory of a run up to `T` (frozen after `T`). -/
noncomputable def trajG (occ : ℕ → Finset ι → Fin s → Option ι) (T : ℕ) (y : ℕ → Fin s) : ℕ → GSt ι σ :=
  fun a => gRun E thr0 θ R K D Lv Bt lev (sUpd D Lv s U occ y) aux0 ωs φ (min a T)

/-- **The in-law step, stated with trajectories.** For multi-compatible layout rules and every function `f` of the
trajectory up to `T` (e.g. the indicator of {no overflow ∧ the copy survives}), the expectations under i.i.d. uniform
slots agree. -/
theorem law_traj_m [NeZero s] (occA occB : ℕ → Finset ι → Fin s → Option ι)
    (hc : ∀ a V, MCompat (occA a V) (occB a V)) (T : ℕ) (f : (ℕ → GSt ι σ) → ℝ) :
    ∑ ω : Fin T → Fin s, Pool.P0070.wR (fun _ => 1 / (s : ℝ)) ω *
        f (trajG E thr0 θ R K D Lv Bt lev s U aux0 ωs φ occB T (extY s ω)) =
      ∑ ω : Fin T → Fin s, Pool.P0070.wR (fun _ => 1 / (s : ℝ)) ω *
        f (trajG E thr0 θ R K D Lv Bt lev s U aux0 ωs φ occA T (extY s ω)) := by
  have hrun : ∀ (occ : ℕ → Finset ι → Fin s → Option ι) (ω : Fin T → Fin s),
      Pool.P0070.run (trStepG E thr0 θ R K D Lv Bt lev s U ωs φ occ) (tr0G aux0) T ω =
        trajG E thr0 θ R K D Lv Bt lev s U aux0 ωs φ occ T (extY s ω) := fun occ ω => by
    funext a; exact run_trStepG E thr0 θ R K D Lv Bt lev s U aux0 ωs φ occ T ω a
  have h := traj_law_m E thr0 θ R K D Lv Bt lev s U aux0 ωs φ occA occB hc T f
  simp only [hrun] at h
  exact h

end Law

section ZInstance

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (D Lv : ℕ) (s : ℕ) (L : ℕ → ι → ℝ)
  (rh : ℕ → ι → (ℕ → ℝ) → Bool)

/-- The observed-content form of P0156's retirement update. It scales an observed loss by `s`: this is the unbiased
importance weight when each member is observed with probability `1/s` (one slot of `s`, or `k` slots of `s·k` as in
`z_law_blowup`). A design whose members hold different numbers of slots (thread-dependent rates) must use its own
update with the weight `1/P(observed)` of each member; `U` may read the holdings from the unit and the members. -/
noncomputable def zU : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → Option ι → (ι → ℝ) × Finset ι :=
  fun a sp est ret o =>
    let inc : ι → ℝ := fun x => if x ∈ ret then 1 else if o = some x then (s : ℝ) * L a x else 0
    (inc, ret ∪ (members D Lv sp).filter (fun x => rh a x (gStep a inc est x) = true))

/-- **P0156's retirement process is slot-driven**: with a layout that ignores the unit, `zUpd = sUpd zU`. -/
theorem zUpd_eq_sUpd (occ : Finset ι → Fin s → Option ι) (y : ℕ → Fin s) :
    zUpd D Lv s L occ y rh = sUpd D Lv s (zU D Lv s L rh) (fun _ => occ) y := rfl

open Classical in
/-- **Instance (one slot per member, P0156's retirement process):** with P0111's capped layouts, the entry-order and
copy-last trajectories of the retirement process have the same law (P0111's `law_occSort_occLast` for `zRun`, before
removing the cap). -/
theorem z_law_cap [NeZero s] (E thr0 : ι → ℕ) (θ : ℝ) (R K : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (c : ι) (T : ℕ) (f : (ℕ → GSt ι (Finset ι)) → ℝ) :
    ∑ ω : Fin T → Fin s, Pool.P0070.wR (fun _ => 1 / (s : ℝ)) ω *
        f (trajG E thr0 θ R K D Lv Bt lev s (zU D Lv s L rh) ∅ ωs φ
          (fun _ => Pool.P0111.capOcc s (occSort s)) T (extY s ω)) =
      ∑ ω : Fin T → Fin s, Pool.P0070.wR (fun _ => 1 / (s : ℝ)) ω *
        f (trajG E thr0 θ R K D Lv Bt lev s (zU D Lv s L rh) ∅ ωs φ
          (fun _ => Pool.P0111.capOcc s (occLast s c)) T (extY s ω)) :=
  law_traj_m E thr0 θ R K D Lv Bt lev s (zU D Lv s L rh) ∅ ωs φ _ _
    (fun _ V => mcompat_of_compat _ _ (Pool.P0111.compat_cap s c V)) T f

open Classical in
/-- **Multi-slot instance (every member holds `k` slots).** The capped entry-order and copy-last layouts of P0111,
blown up so that each member holds `k` of the `s·k` slots (observation probability `1/s`, weight `s` as in `zU`):
the trajectories of the retirement process have the same law. The blown-up layouts are not injective for `k ≥ 2`,
so P0070's `Compat` does not apply; `MCompat` does (`mcompat_blowup`). -/
theorem z_law_blowup (k : ℕ) [NeZero (s * k)] (E thr0 : ι → ℕ) (θ : ℝ) (R K : ℕ) (Bt : ℕ → ℕ)
    (lev : ℕ → ℕ → ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (c : ι) (T : ℕ)
    (f : (ℕ → GSt ι (Finset ι)) → ℝ) :
    ∑ ω : Fin T → Fin (s * k), Pool.P0070.wR (fun _ => 1 / ((s * k : ℕ) : ℝ)) ω *
        f (trajG E thr0 θ R K D Lv Bt lev (s * k) (zU D Lv s L rh) ∅ ωs φ
          (fun _ V => blowup k (Pool.P0111.capOcc s (occSort s) V)) T (extY (s * k) ω)) =
      ∑ ω : Fin T → Fin (s * k), Pool.P0070.wR (fun _ => 1 / ((s * k : ℕ) : ℝ)) ω *
        f (trajG E thr0 θ R K D Lv Bt lev (s * k) (zU D Lv s L rh) ∅ ωs φ
          (fun _ V => blowup k (Pool.P0111.capOcc s (occLast s c) V)) T (extY (s * k) ω)) :=
  law_traj_m E thr0 θ R K D Lv Bt lev (s * k) (zU D Lv s L rh) ∅ ωs φ _ _
    (fun _ V => mcompat_blowup k _ _ (mcompat_of_compat _ _ (Pool.P0111.compat_cap s c V))) T f

end ZInstance

end Pool.P0163
