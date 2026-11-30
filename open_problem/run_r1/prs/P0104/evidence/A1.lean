-- evidence: other unitEnd_fst_tpools
import Pool.P0104.Basic

open Pool.P0104 Pool.P0065 Pool.P0052

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (p : Prm n ι)

/-- On stored pools satisfying P0065's start invariant, the pool component of `unitEnd` is exactly one step of
P0065's `tpools` recursion (merge of the ending threads, then `startPools` at `a + 1`), with cover data `Cm`
and the day's coins. -/
theorem unitEnd_fst_tpools (hD : 0 < p.D) (hLv : 0 < p.Lv) {a : ℕ} {S : ℕ → ℕ → Finset ι}
    (hS : StartOK p.E p.thr0 p.D p.Lv p.Bt a S) (x : Raw p) (hx : x.1 = mkP p S) (β : ι → ℕ) (z : Jd p → Bool) :
    (unitEnd p x a β z).1 = mkP p (startPools p.E p.thr0 p.D p.Lv p.Bt (ωz p z) (a + 1) (fun r =>
      if p.Bt r ∣ a + 1 then
        mergeUpTo p.E (Cm p (Pool.P0078.U x) (fun c d => (x.2.1 c d : ℕ) + β c) a) p.θ p.R p.K
          (φz p z r) a (p.lev r a) (S r)
      else S r)) := by
  have hR : InRange p S := by
    intro r ℓ h
    ext c; simp only [Finset.notMem_empty, iff_false]
    intro hc
    have := hS c r ℓ hc
    omega
  have hpl : ∀ r, pl p x r = S r := fun r => funext fun ℓ => pl_eq_of p hD hLv hR x hx r ℓ
  rw [unitEnd_fst]
  congr 2
  funext r
  simp only [P1of, hpl]

/-- A copy outside the pool reads the outcome of the first unused slot (a query of the default arm) when the
pool has fewer than `Ns` copies: its `β` is not its arm's bit. (Harmless: `unitEnd` reads `β` only on the pool.) -/
theorem bitOf_off_pool {x : Raw p} {c : ι} (hc : c ∉ Pool.P0078.U x) (h : (lst p x).length < p.Ns)
    (o : Fin p.Ns → Bool) : bitOf p x o c = if o ⟨(lst p x).length, h⟩ then 1 else 0 := by
  have hnot : c ∉ lst p x := fun hm => hc ((Finset.mem_sort _).1 hm)
  have hidx : (lst p x).idxOf c = (lst p x).length := List.idxOf_eq_length hnot
  unfold bitOf
  rw [dif_pos (hidx ▸ h)]
  simp only [hidx]
