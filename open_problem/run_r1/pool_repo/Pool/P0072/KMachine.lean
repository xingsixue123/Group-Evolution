import Pool.P0052.PoolProcess
import Pool.P0015.Block
import Pool.P0051.CoinProc

/-!
# The K-query Peng–Rubinstein machine (P0045 C7, part b)

A finite-state `K`-query machine (P0015 `QMachine`) built from P0052's merge operations and designed to run P0052's
sub-pool process (the correspondence is NOT proved here; see below), as used by P0061's one-level
analysis: epochs of `B` rounds; during epoch `a` it plays Hedge (rate `η`, uniform prior) over the copies of the
current pool and queries the arms of all pool copies; at the end of epoch `a` it runs P0052's `mergeUpTo` (levels
`0..lev a`, `K'` filter iterations, chain length `R`, margin `θ`) with fresh filter coins, using cover data rebuilt
from its stored interval losses, then samples the copies of epoch `a+1` into level `0`.

* Copies `Cp n NE = Fin (NE·n)`: copy `c` is arm `armOf c = c % n` entering at epoch `Ep c = c / n`.
* State: levels `0..Lv` (each capped at `M` copies by `capM`, the identity when a level has `≤ M` copies), the
  losses `D c g` of `c`'s arm since the later of the entries of `c` and `g` (bits are added only while both are in
  the pool), and the in-epoch counts `cnt c` (Hedge's cumulative losses), all vanishing
  outside the pool (`Good`).
* `kMachine`: the machine; `Sq Lv M = M (Lv+1)` queries.
* Memory: `card_St_le`, `memBits_kMachine_le`: at most
  `M(Lv+1)·log₂(NE·n+1) + S²·log₂(NE·B+1) + S·log₂(B+1)` bits, `S = M(Lv+1)`.
* Law: `act_bind_next` (the played arm does not affect the next state), `runK` (the deterministic run given the
  initial sampling bits and one coin per round), `lawK` (their product law), `stateDist_kMachine` (the state law is
  the push-forward of `lawK` through `runK`) and `expLoss_kMachine` (expected loss = coin average of Hedge's loss).

The correspondence of `runK` with P0052's `pools` on good runs (no cap binds) is the next part of C7 and is not
proved here. It can only hold under the parameter constraint `lev a < Lv` for every epoch `a < NE` (e.g. `Lv` larger
than the maximal level of the merge schedule): when `lev a ≥ Lv`, P0052's top merge writes level `Lv + 1`, which this
machine does not store (`toN` and `mergedLv` read only levels `0..Lv`), so those copies are discarded. With `Lv = 0`,
`lev ≡ 0`, the pool is emptied at every epoch end.

The kernels read the round number `t` (epoch ends `(t+1) % B = 0`, epoch index `t / B`), so the machine is clocked
(allowed in P0015's `QMachine` model). The memory bound counts only the state; a homogeneous version (P0001
`withClock`, as in the single-query wrappers) costs about `log₂(T+1)` more bits.
-/

open Finset

namespace Pool.P0072

open Pool.P0001 Pool.P0015 Pool.P0030 Pool.P0042

section Defs

variable (n NE B Lv M : ℕ)

/-- Copies: `c` is arm `c % n` entering at epoch `c / n`. -/
abbrev Cp := Fin (NE * n)

variable {n NE}

/-- Entry epoch of a copy. -/
def Ep (c : Cp n NE) : ℕ := c.val / n

variable [NeZero n]

/-- Arm of a copy. -/
def armOf (c : Cp n NE) : Fin n := ⟨c.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

variable (n NE)

/-- Raw machine data: the sub-pools (levels `0..Lv`), the losses `D c g` of `c`'s arm accumulated while both `c` and
`g` are in the pool (i.e. since the later of their entries; `Cdat` uses only `g` entering no earlier than `c`), and the in-epoch cumulative losses `cnt c` (for Hedge). -/
abbrev Raw := (Fin (Lv + 1) → Finset (Cp n NE)) × (Cp n NE → Cp n NE → Fin (NE * B + 1)) ×
  (Cp n NE → Fin (B + 1))

variable {n NE B Lv}

/-- The pool: union of the levels. -/
def pool (L : Fin (Lv + 1) → Finset (Cp n NE)) : Finset (Cp n NE) := univ.biUnion L

/-- Invariant of the machine data: levels have at most `M` copies, data vanish outside the pool. -/
def Good (x : Raw n NE B Lv) : Prop :=
  (∀ ℓ, (x.1 ℓ).card ≤ M) ∧ (∀ c g, ¬ (c ∈ pool x.1 ∧ g ∈ pool x.1) → x.2.1 c g = 0) ∧
    (∀ c, c ∉ pool x.1 → x.2.2 c = 0)

variable (n NE B Lv)

/-- The states of the machine. -/
abbrev St := {x : Raw n NE B Lv // Good M x}

noncomputable scoped instance : Fintype (St n NE B Lv M) := Fintype.ofFinite _

variable {n NE B Lv M}

/-- Saturating addition on `Fin (m+1)`. -/
def sadd {m : ℕ} (x : Fin (m + 1)) (b : ℕ) : Fin (m + 1) := ⟨min (x.val + b) m, by omega⟩

/-- Cap a level at `M` copies (the identity when the level has at most `M` copies). -/
noncomputable def capM (X : Finset (Cp n NE)) : Finset (Cp n NE) := if X.card ≤ M then X else ∅

theorem card_capM_le (X : Finset (Cp n NE)) : (capM (M := M) X).card ≤ M := by
  unfold capM; split_ifs with h
  · exact h
  · simp

/-- Copies of epoch `a` with sampling bit `true`. -/
noncomputable def newAtM (s : Fin n → Bool) (a : ℕ) : Finset (Cp n NE) :=
  univ.filter fun c => Ep c = a ∧ s (armOf c) = true

/-- The pool copies in increasing order. -/
noncomputable def plist (U : Finset (Cp n NE)) : List (Cp n NE) := U.sort (· ≤ ·)

/-- Queried arms: the arms of the pool copies, in order, padded with arm `0`. -/
noncomputable def qlist (S : ℕ) (U : Finset (Cp n NE)) : Fin S → Fin n := fun i =>
  if h : i.val < (plist U).length then armOf ((plist U)[i.val]) else ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩

/-- The observed bit of copy `c`: the bit of its query position. -/
noncomputable def bitOf (S : ℕ) (U : Finset (Cp n NE)) (o : QObs S) (c : Cp n NE) : ℕ :=
  if h : (plist U).idxOf c < S then (o.2 ⟨_, h⟩).toNat else 0

/-- Add one round of observations. -/
noncomputable def addBits (S : ℕ) (x : Raw n NE B Lv) (o : QObs S) : Raw n NE B Lv :=
  (x.1, fun c g => if c ∈ pool x.1 ∧ g ∈ pool x.1 then sadd (x.2.1 c g) (bitOf S (pool x.1) o c) else 0,
    fun c => if c ∈ pool x.1 then sadd (x.2.2 c) (bitOf S (pool x.1) o c) else 0)

theorem good_addBits (S : ℕ) {x : Raw n NE B Lv} (hx : Good M x) (o : QObs S) : Good M (addBits S x o) := by
  refine ⟨hx.1, fun c g h => ?_, fun c h => ?_⟩
  · simp only [addBits] at h ⊢; rw [if_neg h]
  · simp only [addBits] at h ⊢; rw [if_neg h]

end Defs

section Dyn

variable {n NE B Lv M : ℕ} [NeZero n]

/-- Cover data rebuilt from the machine data: `Cdat x c e = D c c − D c g` for a pool copy `g` entering at
`e ≥ E c` (and `D c c` if there is none, e.g. at the current epoch). On breakpoints its interval losses are the
true ones (proved in the correspondence part). -/
noncomputable def Cdat (x : Raw n NE B Lv) (c : Cp n NE) (e : ℕ) : ℝ := by
  classical
  exact ((x.2.1 c c).val : ℝ) -
    (if h : ∃ g, g ∈ pool x.1 ∧ Ep g = e ∧ Ep c ≤ e then ((x.2.1 c (Classical.choose h)).val : ℝ) else 0)

/-- Levels as P0052's `ℕ → Finset`. -/
def toN (L : Fin (Lv + 1) → Finset (Cp n NE)) : ℕ → Finset (Cp n NE) := fun ℓ =>
  if h : ℓ < Lv + 1 then L ⟨ℓ, h⟩ else ∅

/-- Filter coins of one epoch end as P0052's `φ`. -/
def φM {K' : ℕ} (filt : Fin (Lv + 1) × Fin K' × Cp n NE → Bool) : ℕ → ℕ → Fin K' → Cp n NE → Bool :=
  fun _ ℓ k c => if h : ℓ < Lv + 1 then filt (⟨ℓ, h⟩, k, c) else false

variable (θ : ℝ) (R K' : ℕ) (lev : ℕ → ℕ)

/-- The merges at the end of epoch `a` (P0052's `mergeUpTo` with the rebuilt cover data), each level capped.
Only levels `0..Lv` are kept: if `lev a ≥ Lv`, the copies that P0052's top merge sends to level `Lv + 1` are
discarded, so this matches P0052's process only when `lev a < Lv`. -/
noncomputable def mergedLv (x : Raw n NE B Lv) (filt : Fin (Lv + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) :
    Fin (Lv + 1) → Finset (Cp n NE) := fun ℓ =>
  capM (M := M) (Pool.P0052.mergeUpTo Ep (Cdat x) θ R K' (φM filt) a (lev a) (toN x.1) ℓ)

/-- End of epoch `a`: merges, then the copies of epoch `a+1` enter level `0`; data of new copies start at `0`,
Hedge counts are reset. -/
noncomputable def endEpoch (x : Raw n NE B Lv) (s : Fin n → Bool)
    (filt : Fin (Lv + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) : Raw n NE B Lv := by
  classical
  exact
  let L1 := mergedLv (M := M) θ R K' lev x filt a
  let new : Finset (Cp n NE) := newAtM s (a + 1)
  let L2 := Function.update L1 0 (capM (M := M) (L1 0 ∪ new))
  (L2, fun c g => if c ∈ pool L2 ∧ g ∈ pool L2 ∧ c ∉ new ∧ g ∉ new then x.2.1 c g else 0, fun _ => 0)

theorem good_endEpoch (x : Raw n NE B Lv) (s : Fin n → Bool) (filt : Fin (Lv + 1) × Fin K' × Cp n NE → Bool)
    (a : ℕ) : Good M (endEpoch (M := M) θ R K' lev x s filt a) := by
  classical
  refine ⟨fun ℓ => ?_, fun c g h => ?_, fun c _ => rfl⟩
  · simp only [endEpoch]
    by_cases hℓ : ℓ = 0
    · subst hℓ; rw [Function.update_self]; exact card_capM_le _
    · rw [Function.update_of_ne hℓ]; exact card_capM_le _
  · simp only [endEpoch] at h ⊢
    rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]

/-- Initial data: the copies of epoch `0` in level `0`. -/
noncomputable def initRaw (s : Fin n → Bool) : Raw n NE B Lv :=
  (Function.update (fun _ => ∅) 0 (capM (M := M) (newAtM s 0)), fun _ _ => 0, fun _ => 0)

theorem good_initRaw (s : Fin n → Bool) : Good M (initRaw (n := n) (NE := NE) (B := B) (Lv := Lv) (M := M) s) := by
  refine ⟨fun ℓ => ?_, fun _ _ _ => rfl, fun _ _ => rfl⟩
  simp only [initRaw]
  by_cases hℓ : ℓ = 0
  · subst hℓ; rw [Function.update_self]; exact card_capM_le _
  · rw [Function.update_of_ne hℓ]; simp

end Dyn

section Machine

variable {n NE B Lv M : ℕ} [NeZero n]

/-- Hedge weights over the pool. -/
noncomputable def hw (η : ℝ) (x : Raw n NE B Lv) (c : Cp n NE) : ℝ :=
  if c ∈ pool x.1 then Real.exp (-η * ((x.2.2 c).val : ℝ)) else 0

theorem hw_nonneg (η : ℝ) (x : Raw n NE B Lv) (c : Cp n NE) : 0 ≤ hw η x c := by
  unfold hw; split_ifs <;> positivity

theorem sum_hw_pos (η : ℝ) (x : Raw n NE B Lv) (h : (pool x.1).Nonempty) : 0 < ∑ c, hw η x c := by
  obtain ⟨c, hc⟩ := h
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun c _ => hw_nonneg η x c) (Finset.mem_univ c))
  unfold hw; rw [if_pos hc]; positivity

/-- Hedge's distribution over pool copies. -/
noncomputable def hedgePMF (η : ℝ) (x : Raw n NE B Lv) (h : (pool x.1).Nonempty) : PMF (Cp n NE) :=
  PMF.ofFintype (fun c => ENNReal.ofReal (hw η x c / ∑ c', hw η x c')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => div_nonneg (hw_nonneg η x c)
      (Finset.sum_nonneg fun c' _ => hw_nonneg η x c')), ← Finset.sum_div,
      div_self (sum_hw_pos η x h).ne', ENNReal.ofReal_one])

variable (n NE B Lv M)

/-- Number of queries: the pool has at most `M (Lv + 1)` copies. -/
abbrev Sq := M * (Lv + 1)

variable {n NE B Lv M}

/-- The action: play Hedge's copy's arm, query the arms of all pool copies. -/
noncomputable def actM (η : ℝ) (x : Raw n NE B Lv) : PMF (QAct n (Sq Lv M)) := by
  classical
  exact if h : (pool x.1).Nonempty then
      (hedgePMF η x h).map fun c => (armOf c, qlist (Sq Lv M) (pool x.1))
    else PMF.pure (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, qlist (Sq Lv M) (pool x.1))

/-- Coin law at an epoch end: sampling bits (probability `pS`) and filter bits (probability `q`). -/
noncomputable def coinM (K' : ℕ) (pS q : ℝ) (hS : ∀ _ : Fin n, 0 ≤ pS ∧ pS ≤ 1)
    (hq : ∀ _ : Fin (Lv + 1) × Fin K' × Cp n NE, 0 ≤ q ∧ q ≤ 1) :
    PMF ((Fin n → Bool) × (Fin (Lv + 1) × Fin K' × Cp n NE → Bool)) :=
  (Pool.P0051.bernVec (fun _ => pS) hS).bind fun s =>
    (Pool.P0051.bernVec (fun _ => q) hq).map fun f => (s, f)

variable (n NE B Lv M)

/-- **The K-query Peng–Rubinstein machine** (one level, built from P0052's merge operations; intended to run P0052's
process when `lev a < Lv` for all epochs `a < NE`, which is not proved here): epochs of `B` rounds, Hedge over the
pool within each epoch, merges with fresh filter coins at each epoch end, new copies sampled at each epoch start.
The kernels read the round `t`, so the machine is clocked. -/
noncomputable abbrev kMachine (θ : ℝ) (R K' : ℕ) (lev : ℕ → ℕ) (η pS q : ℝ) (hS : ∀ _ : Fin n, 0 ≤ pS ∧ pS ≤ 1)
    (hq : ∀ _ : Fin (Lv + 1) × Fin K' × Cp n NE, 0 ≤ q ∧ q ≤ 1) : QMachine n (Sq Lv M) where
  State := St n NE B Lv M
  init := (Pool.P0051.bernVec (fun _ => pS) hS).map fun s => ⟨initRaw s, good_initRaw s⟩
  act _ x := actM η x.1
  next t x _ o :=
    if (t + 1) % B = 0 then
      (coinM K' pS q hS hq).map fun r =>
        ⟨endEpoch (M := M) θ R K' lev (addBits (Sq Lv M) x.1 o) r.1 r.2 (t / B),
          good_endEpoch θ R K' lev _ _ _ _⟩
    else PMF.pure ⟨addBits (Sq Lv M) x.1 o, good_addBits _ x.2 o⟩

end Machine

section Memory

variable {n NE B Lv M : ℕ} [NeZero n]

theorem length_plist (U : Finset (Cp n NE)) : (plist U).length = U.card := Finset.length_sort _

theorem mem_plist {U : Finset (Cp n NE)} {c : Cp n NE} : c ∈ plist U ↔ c ∈ U := Finset.mem_sort _

theorem card_pool_le {L : Fin (Lv + 1) → Finset (Cp n NE)} (h : ∀ ℓ, (L ℓ).card ≤ M) :
    (pool L).card ≤ M * (Lv + 1) := by
  calc (pool L).card ≤ ∑ ℓ, (L ℓ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ℓ : Fin (Lv + 1), M := Finset.sum_le_sum fun ℓ _ => h ℓ
    _ = M * (Lv + 1) := by simp [mul_comm]

/-- A finset with at most `m` elements is determined by its sorted list read at positions `< m`. -/
theorem sort_inj {m : ℕ} {X Y : Finset (Cp n NE)} (hX : X.card ≤ m) (hY : Y.card ≤ m)
    (h : ∀ i : Fin m, (plist X)[i.val]? = (plist Y)[i.val]?) : X = Y := by
  have hl : plist X = plist Y := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < m
    · exact h ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by rw [length_plist]; omega),
        List.getElem?_eq_none (by rw [length_plist]; omega)]
  have h1 : (plist X).toFinset = X := Finset.sort_toFinset (s := X) (r := (· ≤ ·))
  have h2 : (plist Y).toFinset = Y := Finset.sort_toFinset (s := Y) (r := (· ≤ ·))
  rw [← h1, ← h2]
  exact congrArg List.toFinset hl

/-- Position of a pool copy in the sorted pool. -/
theorem plist_idx {U : Finset (Cp n NE)} {c : Cp n NE} (hc : c ∈ U) :
    ∃ i, ∃ h : i < (plist U).length, (plist U)[i] = c :=
  List.getElem_of_mem (mem_plist.mpr hc)

variable (n NE B Lv M)

/-- The compact code of a state. -/
abbrev Code := (Fin (Lv + 1) → Fin M → Option (Cp n NE)) × (Fin (Sq Lv M) → Fin (Sq Lv M) → Fin (NE * B + 1)) ×
  (Fin (Sq Lv M) → Fin (B + 1))

variable {n NE B Lv M}

/-- Encode a state. -/
noncomputable def encode (x : St n NE B Lv M) : Code n NE B Lv M :=
  (fun ℓ i => (plist (x.1.1 ℓ))[i.val]?,
   fun i j => match (plist (pool x.1.1))[i.val]?, (plist (pool x.1.1))[j.val]? with
     | some c, some g => x.1.2.1 c g
     | _, _ => 0,
   fun i => match (plist (pool x.1.1))[i.val]? with
     | some c => x.1.2.2 c
     | none => 0)

theorem encode_injective : Function.Injective (encode (n := n) (NE := NE) (B := B) (Lv := Lv) (M := M)) := by
  rintro ⟨⟨L, D, cn⟩, hx⟩ ⟨⟨L', D', cn'⟩, hy⟩ h
  simp only [encode, Prod.mk.injEq] at h
  obtain ⟨hL, hD, hc⟩ := h
  have hLL : L = L' := by
    funext ℓ
    exact sort_inj (hx.1 ℓ) (hy.1 ℓ) fun i => congrFun (congrFun hL ℓ) i
  subst hLL
  have hS : (pool L).card ≤ Sq Lv M := card_pool_le hx.1
  have hDD : D = D' := by
    funext c g
    by_cases hcg : c ∈ pool L ∧ g ∈ pool L
    · obtain ⟨i, hi, hci⟩ := plist_idx hcg.1
      obtain ⟨j, hj, hgj⟩ := plist_idx hcg.2
      have hi' : i < Sq Lv M := by rw [length_plist] at hi; omega
      have hj' : j < Sq Lv M := by rw [length_plist] at hj; omega
      have := congrFun (congrFun hD ⟨i, hi'⟩) ⟨j, hj'⟩
      simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hci, hgj] at this
      exact this
    · exact (hx.2.1 c g hcg).trans (hy.2.1 c g hcg).symm
  have hcc : cn = cn' := by
    funext c
    by_cases hcU : c ∈ pool L
    · obtain ⟨i, hi, hci⟩ := plist_idx hcU
      have hi' : i < Sq Lv M := by rw [length_plist] at hi; omega
      have := congrFun hc ⟨i, hi'⟩
      simp only [List.getElem?_eq_getElem hi, hci] at this
      exact this
    · exact (hx.2.2 c hcU).trans (hy.2.2 c hcU).symm
  subst hDD; subst hcc
  rfl

theorem card_St_le : Fintype.card (St n NE B Lv M) ≤
    ((NE * n + 1) ^ M) ^ (Lv + 1) * ((NE * B + 1) ^ (Sq Lv M)) ^ (Sq Lv M) * (B + 1) ^ (Sq Lv M) := by
  calc Fintype.card (St n NE B Lv M) ≤ Fintype.card (Code n NE B Lv M) :=
        Fintype.card_le_of_injective _ encode_injective
    _ = _ := by simp [Code, Fintype.card_option, Fintype.card_fin, Fintype.card_prod]; ring

theorem card_St_pos : 0 < Fintype.card (St n NE B Lv M) :=
  Fintype.card_pos_iff.mpr ⟨⟨(fun _ => ∅, fun _ _ => 0, fun _ => 0),
    fun _ => by simp, fun _ _ _ => rfl, fun _ _ => rfl⟩⟩

/-- **Memory of the machine**: at most `M(Lv+1)·log₂(NE·n+1) + S²·log₂(NE·B+1) + S·log₂(B+1)` bits,
`S = M(Lv+1)`. This counts the state only; the machine is clocked (its kernels read `t`), and a homogeneous version
costs about `log₂(T+1)` more bits. -/
theorem memBits_kMachine_le (θ : ℝ) (R K' : ℕ) (lev : ℕ → ℕ) (η pS q : ℝ) (hS : ∀ _ : Fin n, 0 ≤ pS ∧ pS ≤ 1)
    (hq : ∀ _ : Fin (Lv + 1) × Fin K' × Cp n NE, 0 ≤ q ∧ q ≤ 1) :
    (kMachine n NE B Lv M θ R K' lev η pS q hS hq).memBits ≤
      (M * (Lv + 1) : ℕ) * Real.logb 2 (NE * n + 1) + ((Sq Lv M) * (Sq Lv M) : ℕ) * Real.logb 2 (NE * B + 1) +
        (Sq Lv M : ℕ) * Real.logb 2 (B + 1) := by
  unfold QMachine.memBits
  have hpos : (0 : ℝ) < Fintype.card (St n NE B Lv M) := by exact_mod_cast card_St_pos
  calc Real.logb 2 (Fintype.card (kMachine n NE B Lv M θ R K' lev η pS q hS hq).State)
      ≤ Real.logb 2 ((((NE * n + 1) ^ M) ^ (Lv + 1) * ((NE * B + 1) ^ (Sq Lv M)) ^ (Sq Lv M) *
          (B + 1) ^ (Sq Lv M) : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast card_St_le)
    _ = _ := by
        push_cast
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
          ← pow_mul, ← pow_mul, Real.logb_pow, Real.logb_pow, Real.logb_pow]
        push_cast; ring

end Memory

section Law

variable {n NE B Lv M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ) (lev : ℕ → ℕ) (η : ℝ)

/-- The coins of one round (used only at epoch ends). -/
abbrev Coin (n NE Lv K' : ℕ) := (Fin n → Bool) × (Fin (Lv + 1) × Fin K' × Cp n NE → Bool)

/-- One deterministic transition at round `t`, given the round's coin (the queried bits are the bits of the pool
copies' arms; the played arm does not matter). -/
noncomputable def stepR (ℓ : LossSeq n) (t : ℕ) (x : St n NE B Lv M) (r : Coin n NE Lv K') : St n NE B Lv M :=
  if (t + 1) % B = 0 then
    ⟨endEpoch (M := M) θ R K' lev (addBits (Sq Lv M) x.1 (qobs (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
      qlist (Sq Lv M) (pool x.1.1)) (ℓ t))) r.1 r.2 (t / B), good_endEpoch θ R K' lev _ _ _ _⟩
  else ⟨addBits (Sq Lv M) x.1 (qobs (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, qlist (Sq Lv M) (pool x.1.1)) (ℓ t)),
    good_addBits _ x.2 _⟩

/-- The added bits depend only on the queried arms, not on the played arm. -/
theorem addBits_qobs (S : ℕ) (x : Raw n NE B Lv) (i j : Fin n) (Q : Fin S → Fin n) (v : Fin n → Bool) :
    addBits S x (qobs (i, Q) v) = addBits S x (qobs (j, Q) v) := by
  simp [addBits, bitOf, qobs]

/-- Averaging over the action: the next state does not depend on the played arm. -/
theorem act_bind_next (pS q : ℝ) (hS : ∀ _ : Fin n, 0 ≤ pS ∧ pS ≤ 1)
    (hq : ∀ _ : Fin (Lv + 1) × Fin K' × Cp n NE, 0 ≤ q ∧ q ≤ 1) (ℓ : LossSeq n) (t : ℕ)
    (x : St n NE B Lv M) :
    ((kMachine n NE B Lv M θ R K' lev η pS q hS hq).act t x).bind
      (fun a => (kMachine n NE B Lv M θ R K' lev η pS q hS hq).next t x a (qobs a (ℓ t))) =
      (coinM K' pS q hS hq).map (stepR θ R K' lev ℓ t x) := by
  classical
  have hconst : ∀ a : QAct n (Sq Lv M), a.2 = qlist (Sq Lv M) (pool x.1.1) →
      (kMachine n NE B Lv M θ R K' lev η pS q hS hq).next t x a (qobs a (ℓ t)) =
        (coinM K' pS q hS hq).map (stepR θ R K' lev ℓ t x) := by
    rintro ⟨i, Q⟩ hQ
    simp only at hQ
    subst hQ
    show (if (t + 1) % B = 0 then _ else _) = _
    by_cases h : (t + 1) % B = 0
    · rw [if_pos h]
      congr 1; funext r
      apply Subtype.ext
      simp only [stepR, if_pos h]
      rw [addBits_qobs]
    · rw [if_neg h]
      have hs : stepR θ R K' lev ℓ t x = Function.const _
          ⟨addBits (Sq Lv M) x.1 (qobs (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
            qlist (Sq Lv M) (pool x.1.1)) (ℓ t)), good_addBits _ x.2 _⟩ := by
        funext r; simp only [stepR, if_neg h, Function.const_apply]
      rw [hs, PMF.map_const]
      congr 2
  show (actM η x.1).bind _ = _
  unfold actM
  split_ifs with h
  · rw [PMF.bind_map]
    calc _ = (hedgePMF η x.1 h).bind (fun _ => (coinM K' pS q hS hq).map (stepR θ R K' lev ℓ t x)) := by
          congr 1; funext c; exact hconst _ rfl
      _ = _ := PMF.bind_const _ _
  · rw [PMF.pure_bind]; exact hconst _ rfl

variable (pS q : ℝ) (hS : ∀ _ : Fin n, 0 ≤ pS ∧ pS ≤ 1) (hq : ∀ _ : Fin (Lv + 1) × Fin K' × Cp n NE, 0 ≤ q ∧ q ≤ 1)

/-- The deterministic run: initial sampling bits `s0`, then one coin per round (read only at epoch ends). -/
noncomputable def runK (ℓ : LossSeq n) (s0 : Fin n → Bool) : (t : ℕ) → (Fin t → Coin n NE Lv K') → St n NE B Lv M
  | 0, _ => ⟨initRaw s0, good_initRaw s0⟩
  | t + 1, ω => stepR θ R K' lev ℓ t (runK ℓ s0 t (Fin.init ω)) (ω (Fin.last t))

/-- The law of the coins of the first `t` rounds (with the initial sampling bits). -/
noncomputable def lawK : (t : ℕ) → PMF ((Fin n → Bool) × (Fin t → Coin n NE Lv K'))
  | 0 => (Pool.P0051.bernVec (fun _ => pS) hS).map fun s => (s, fun i => i.elim0)
  | t + 1 => (lawK t).bind fun p => (coinM K' pS q hS hq).map fun r => (p.1, Fin.snoc p.2 r)

/-- **The state law of the machine is the push-forward of the coin law through the deterministic run.** -/
theorem stateDist_kMachine (ℓ : LossSeq n) (t : ℕ) :
    (kMachine n NE B Lv M θ R K' lev η pS q hS hq).stateDist ℓ t =
      (lawK (n := n) (NE := NE) (Lv := Lv) (K' := K') pS q hS hq t).map
        fun p => runK (B := B) (M := M) θ R K' lev ℓ p.1 t p.2 := by
  induction t with
  | zero =>
    show (Pool.P0051.bernVec (fun _ => pS) hS).map _ = _
    simp only [lawK, PMF.map_comp]
    rfl
  | succ t ih =>
    rw [QMachine.stateDist, ih, PMF.bind_map, lawK, PMF.map_bind]
    congr 1; funext p
    simp only [Function.comp_apply]
    rw [act_bind_next θ R K' lev η pS q hS hq ℓ t, PMF.map_comp]
    congr 1; funext r
    simp [runK, Fin.init_snoc, Fin.snoc_last]

/-- Hedge's expected loss at round `t` in state `x`. -/
noncomputable def hedgeAt (ℓ : LossSeq n) (t : ℕ) (x : St n NE B Lv M) : ℝ :=
  E (actM (M := M) η x.1) fun a => ((ℓ t a.1).toNat : ℝ)

/-- **Expected loss**: the coin average of Hedge's loss at the deterministic run. -/
theorem expLoss_kMachine (ℓ : LossSeq n) (t : ℕ) :
    (kMachine n NE B Lv M θ R K' lev η pS q hS hq).expLoss ℓ t =
      E (lawK (n := n) (NE := NE) (Lv := Lv) (K' := K') pS q hS hq t)
        fun p => hedgeAt η ℓ t (runK (B := B) (M := M) θ R K' lev ℓ p.1 t p.2) := by
  classical
  rw [QMachine.expLoss_eq, stateDist_kMachine, E_map]
  rfl

end Law

end Pool.P0072
