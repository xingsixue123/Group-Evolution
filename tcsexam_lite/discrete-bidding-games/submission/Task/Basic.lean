/-
Self-contained statement layer for a theorem in the theory of threshold
budgets in energy discrete-bidding games: existence of a compact
budget-agnostic winning strategy for Pres with an explicit energy bound.

The fixed part (everything above the end-of-fixed-part marker line) is the
definition layer the main theorem's statement needs: the budget domain `N*`
with its operators and tie-breaking advantage, arenas, configurations,
strategies, plays, the energy objective, the value-iteration recursion
`mu_n`, the post-truncated sequence, the recursively trimmed operator
iterate and its fixed point `mu`, the threshold
budget `Th`, `Trim` and the budget-agnostic predicate, and the explicit
energy bound of the main theorem. The determinacy of reachability
discrete-bidding games is packaged as the proposition
`ReachabilityDetermined` and appears as a hypothesis of the main theorem.

Fidelity deviations from the source text are documented in
`tests/reference/concept-ledger.md` of the packaged task.
-/

import Mathlib

namespace DiscreteBidding

/-! ## Budgets with the tie-breaking advantage (the set `ℕ*`) -/

/-- A budget in `ℕ* = {0, 0*, 1, 1*, ...}`: `⟨n, false⟩` is the plain budget
`n` and `⟨n, true⟩` is `n*`, i.e. `n` together with the tie-breaking
advantage. The natural order is `0 ≺ 0* ≺ 1 ≺ 1* ≺ ...`. -/
structure Bdg where
  val : ℕ
  star : Bool
deriving DecidableEq

namespace Bdg

/-- The doubled value: `dbl ⟨n, false⟩ = 2n`, `dbl ⟨n, true⟩ = 2n + 1`. The
order on `ℕ*` is the pullback of the order on `ℕ` along `dbl`. -/
def dbl (b : Bdg) : ℕ := 2 * b.val + b.star.toNat

theorem dbl_injective : Function.Injective dbl := by
  intro a b h
  obtain ⟨av, as⟩ := a
  obtain ⟨bv, bs⟩ := b
  simp only [dbl] at h
  cases as <;> cases bs <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
  · have : av = bv := by omega
    subst this; rfl
  · omega
  · omega
  · have : av = bv := by omega
    subst this; rfl

instance instLE : LE Bdg where le a b := dbl a ≤ dbl b
instance instLT : LT Bdg where lt a b := dbl a < dbl b

theorem le_iff_dbl (a b : Bdg) : a ≤ b ↔ dbl a ≤ dbl b := Iff.rfl
theorem lt_iff_dbl (a b : Bdg) : a < b ↔ dbl a < dbl b := Iff.rfl

instance : DecidableRel (· ≤ · : Bdg → Bdg → Prop) :=
  fun a b => inferInstanceAs (Decidable (dbl a ≤ dbl b))
instance : DecidableRel (· < · : Bdg → Bdg → Prop) :=
  fun a b => inferInstanceAs (Decidable (dbl a < dbl b))

instance : LinearOrder Bdg where
  le_refl a := Nat.le_refl _
  le_trans a b c := Nat.le_trans
  lt_iff_le_not_ge a b := by
    show dbl a < dbl b ↔ dbl a ≤ dbl b ∧ ¬dbl b ≤ dbl a
    omega
  le_antisymm a b hab hba := dbl_injective (Nat.le_antisymm hab hba)
  le_total a b := Nat.le_total _ _
  toDecidableLE := inferInstance

/-- Addition on `ℕ*`: `x* ⊕ y = x ⊕ y* = (x+y)*`,
`x ⊕ y = x+y` (plain) and `x* ⊕ y* = x+y+1` (plain). -/
def add (a b : Bdg) : Bdg :=
  if a.star && b.star then ⟨a.val + b.val + 1, false⟩ else ⟨a.val + b.val, a.star || b.star⟩

/-- Subtraction on `ℕ*`: `x* ⊖ y = (x−y)*`, `x* ⊖ y* = x−y`,
`x ⊖ y = x−y`, `x ⊖ y* = (x−y−1)*`. Subtraction of naturals is truncated at
`0`; the source text only uses `⊖` when the result is a genuine element of
`ℕ*`, i.e. when `dbl b ≤ dbl a` (see `dbl_sub`). -/
def sub (a b : Bdg) : Bdg :=
  ⟨a.val - b.val - (if !a.star && b.star then 1 else 0), a.star != b.star⟩

theorem dbl_add (a b : Bdg) : dbl (add a b) = dbl a + dbl b := by
  obtain ⟨av, as⟩ := a
  obtain ⟨bv, bs⟩ := b
  cases as <;> cases bs <;> simp [add, dbl] <;> omega

theorem dbl_sub (a b : Bdg) (h : dbl b ≤ dbl a) : dbl (sub a b) = dbl a - dbl b := by
  obtain ⟨av, as⟩ := a
  obtain ⟨bv, bs⟩ := b
  simp only [dbl] at h
  cases as <;> cases bs <;> simp only [Bool.toNat_false, Bool.toNat_true] at h <;>
    simp [sub, dbl] <;> omega

/-- The zero budget `0` (plain). -/
def zero : Bdg := ⟨0, false⟩
/-- The starred zero `0*`: the successor/predecessor step of the `ℕ*`
order. -/
def zeroStar : Bdg := ⟨0, true⟩

theorem dbl_zero : dbl zero = 0 := rfl
theorem dbl_zeroStar : dbl zeroStar = 1 := rfl

/-- Successor in the `ℕ*` order: `B ⊕ 0*`. -/
def succB (b : Bdg) : Bdg := add b zeroStar
/-- Predecessor in the `ℕ*` order: `B ⊖ 0*`. -/
def predB (b : Bdg) : Bdg := sub b zeroStar

theorem dbl_succB (b : Bdg) : dbl (succB b) = dbl b + 1 := by
  rw [succB, dbl_add, dbl_zeroStar]

theorem dbl_predB (b : Bdg) (h : 1 ≤ dbl b) : dbl (predB b) = dbl b - 1 := by
  rw [predB, dbl_sub b zeroStar (by rw [dbl_zeroStar]; exact h), dbl_zeroStar]

theorem le_add_right (a b : Bdg) : a ≤ add a b := by
  rw [le_iff_dbl, dbl_add]; omega

/-- The minimal bid that lets the opponent "trump" a bid `b` when the bidder's
budget is `B`: if the bidder holds the advantage (`B` starred)
and did not use it (`b` plain), the trump bid is `b` itself (a tie is won by
the player without the advantage); otherwise it is `b ⊕ 0*`. -/
def trump (B b : Bdg) : Bdg := if B.star && !b.star then b else add b zeroStar

theorem dbl_trump (B b : Bdg) :
    dbl (trump B b) = if B.star && !b.star then dbl b else dbl b + 1 := by
  unfold trump
  split_ifs with h
  · rfl
  · rw [dbl_add, dbl_zeroStar]

theorem dbl_le_trump (B b : Bdg) : dbl b ≤ dbl (trump B b) := by
  rw [dbl_trump]; split_ifs <;> omega

/-- The finite set of budgets `≤ B` (the legal bids of a player whose budget
is `B`). -/
def budgetsLE (B : Bdg) : Finset Bdg :=
  (((Finset.range (B.val + 1)) ×ˢ ({false, true} : Finset Bool)).image
    (fun p => ⟨p.1, p.2⟩)).filter (· ≤ B)

theorem mem_budgetsLE {B b : Bdg} : b ∈ budgetsLE B ↔ b ≤ B := by
  simp only [budgetsLE, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨i, s⟩, ⟨_, _⟩, hieq⟩, hle⟩
    subst hieq
    exact hle
  · intro h
    obtain ⟨bv, bs⟩ := b
    obtain ⟨Bv, Bs⟩ := B
    have hd : dbl ⟨bv, bs⟩ ≤ dbl ⟨Bv, Bs⟩ := h
    have hval : bv ≤ Bv := by
      simp only [dbl] at hd
      cases bs <;> cases Bs <;>
        simp only [Bool.toNat_false, Bool.toNat_true] at hd ⊢ <;> omega
    refine ⟨⟨⟨bv, bs⟩, ⟨by simp; omega, by cases bs <;> simp⟩, rfl⟩, h⟩

theorem budgetsLE_nonempty (B : Bdg) : (budgetsLE B).Nonempty :=
  ⟨zero, mem_budgetsLE.mpr (by rw [le_iff_dbl, dbl_zero]; omega)⟩

theorem mem_budgetsLE_self (B : Bdg) : B ∈ budgetsLE B := mem_budgetsLE.mpr (le_refl B)

/-- The legal bids of a player whose budget is `B`: the elements of the
`ℕ*`-interval `[0, B]` that are plain whenever `B` is plain. Only the player
holding the tie-breaking advantage can bid starred values — bidding `b*`
means "bid `b` and use the advantage in case of a tie". -/
def legalBids (B : Bdg) : Finset Bdg := (budgetsLE B).filter (fun b => !b.star || B.star)

theorem mem_legalBids {B b : Bdg} : b ∈ legalBids B ↔ b ≤ B ∧ (!b.star || B.star) := by
  simp only [legalBids, Finset.mem_filter]
  constructor
  · intro h; exact ⟨mem_budgetsLE.mp h.1, h.2⟩
  · intro h; exact ⟨mem_budgetsLE.mpr h.1, h.2⟩

theorem legalBids_nonempty (B : Bdg) : (legalBids B).Nonempty :=
  ⟨zero, mem_legalBids.mpr ⟨by rw [le_iff_dbl, dbl_zero]; omega, by simp [zero]⟩⟩

/-- Who wins a bidding at Player-1 budget `B` with bids `b1`, `b2`: `true` iff
Player 1 wins. Bids are compared as elements of `ℕ*`; a tie is won by the
player *not* holding the tie-breaking advantage (Player 1 holds it iff `B` is
starred). -/
def presWinsBid (B b1 b2 : Bdg) : Bool :=
  if b2 < b1 then true else if b1 < b2 then false else !B.star

end Bdg

/-! ## The arena -/

/-- An energy bidding game arena `⟨V, E, k, w⟩`: a finite
directed graph with `N ≥ 1` vertices (each vertex has at least one outgoing
edge), total budget `k ∈ ℕ` (so Player 1's budget ranges over `[k]`, and
Player 2's budget is the complement), and integer edge weights bounded in
absolute value by `W`. -/
structure BArena where
  N : ℕ
  hN : 0 < N
  succ : Fin N → Finset (Fin N)
  hsucc : ∀ v, (succ v).Nonempty
  k : ℕ
  W : ℕ
  w : Fin N → Fin N → ℤ
  hw : ∀ u v, |w u v| ≤ W

namespace BArena

/-- The maximal element `k*` of the budget range `[k]`. -/
def kStar (G : BArena) : Bdg := ⟨G.k, true⟩
/-- The overflow threshold value `k + 1` (plain): the threshold budget of a
vertex from which no budget suffices. -/
def kPlus (G : BArena) : Bdg := ⟨G.k + 1, false⟩

theorem dbl_kStar (G : BArena) : Bdg.dbl (kStar G) = 2 * G.k + 1 := by simp [kStar, Bdg.dbl]
theorem dbl_kPlus (G : BArena) : Bdg.dbl (kPlus G) = 2 * G.k + 2 := by
  simp [kPlus, Bdg.dbl]; omega

theorem kStar_lt_kPlus (G : BArena) : kStar G < kPlus G := by
  rw [Bdg.lt_iff_dbl, dbl_kStar, dbl_kPlus]; omega

/-- A configuration `⟨v, B⟩`: the token is at vertex `v` and Player 1's
(Pres/Max) budget is `B`; Player 2's budget is implicitly `k* ⊖ B`. -/
structure Config (G : BArena) where
  v : Fin G.N
  B : Bdg
deriving DecidableEq

/-- The transition of the bidding game: the higher bidder moves the token
to their chosen vertex and pays their bid to the opponent; ties are won by
the player without the advantage. -/
def trans (G : BArena) (c : Config G) (a1 a2 : Bdg × Fin G.N) : Config G :=
  if Bdg.presWinsBid c.B a1.1 a2.1 then ⟨a1.2, Bdg.sub c.B a1.1⟩ else ⟨a2.2, Bdg.add c.B a2.1⟩

/-- A strategy: a history-dependent choice of a bid and a next vertex
(strategies are functions from histories to actions). -/
def Strategy (G : BArena) := List (Config G) → Bdg × Fin G.N

/-- Legality of a Player-1 (Pres) strategy: the bid stays within Player 1's
budget, is plain unless Player 1 holds the advantage, and the chosen vertex
is a neighbor of the current one. -/
def PresLegal (G : BArena) (σ : Strategy G) : Prop :=
  ∀ h c, h.getLast? = some c →
    (σ h).1 ≤ c.B ∧ ((σ h).1.star → c.B.star) ∧ (σ h).2 ∈ G.succ c.v

/-- Legality of a Player-2 (Cons) strategy: the bid stays within Player 2's
budget `k* ⊖ B`, is plain unless Player 2 holds the advantage (i.e. `B` is
plain), and the chosen vertex is a neighbor. -/
def ConsLegal (G : BArena) (τ : Strategy G) : Prop :=
  ∀ h c, h.getLast? = some c →
    (τ h).1 ≤ Bdg.sub (kStar G) c.B ∧ ((τ h).1.star → !(c.B.star)) ∧ (τ h).2 ∈ G.succ c.v

/-- The state of the play after `n` turns: the current configuration together
with the history (the list of configurations visited so far, oldest
first). -/
def playState (G : BArena) (σ τ : Strategy G) (c0 : Config G) (n : ℕ) :
    Config G × List (Config G) :=
  Nat.rec (motive := fun _ => Config G × List (Config G)) (c0, [c0])
    (fun _ p =>
      let c' := G.trans p.1 (σ p.2) (τ p.2)
      (c', p.2 ++ [c'])) n

/-- The configuration reached after `n` turns. -/
def play (G : BArena) (σ τ : Strategy G) (c0 : Config G) (n : ℕ) : Config G :=
  (G.playState σ τ c0 n).1
/-- The history after `n` turns (length `n + 1`, last entry = current). -/
def hist (G : BArena) (σ τ : Strategy G) (c0 : Config G) (n : ℕ) : List (Config G) :=
  (G.playState σ τ c0 n).2

theorem play_zero (G : BArena) (σ τ : Strategy G) (c0 : Config G) :
    G.play σ τ c0 0 = c0 := rfl

theorem play_succ (G : BArena) (σ τ : Strategy G) (c0 : Config G) (n : ℕ) :
    G.play σ τ c0 (n + 1) =
      G.trans (G.play σ τ c0 n) (σ (G.hist σ τ c0 n)) (τ (G.hist σ τ c0 n)) := rfl

theorem hist_length (G : BArena) (σ τ : Strategy G) (c0 : Config G) (n : ℕ) :
    (G.hist σ τ c0 n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show ((G.playState σ τ c0 m).2 ++ [_]).length = m + 1 + 1
    rw [List.length_append, List.length_singleton]
    show (G.hist σ τ c0 m).length + 1 = m + 2
    rw [ih]

theorem hist_getLast (G : BArena) (σ τ : Strategy G) (c0 : Config G) (n : ℕ) :
    (G.hist σ τ c0 n).getLast? = some (G.play σ τ c0 n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show ((G.playState σ τ c0 m).2 ++ [_]).getLast? = some _
    rw [List.getLast?_append]
    rfl

/-- The accumulated weight along the first `n` turns of the play:
`sum(π≤n) = Σ_{j<n} w(v_j, v_{j+1})`. -/
def pathWeight (G : BArena) (σ τ : Strategy G) (c0 : Config G) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, G.w (G.play σ τ c0 j).v (G.play σ τ c0 (j + 1)).v

theorem pathWeight_zero (G : BArena) (σ τ : Strategy G) (c0 : Config G) :
    G.pathWeight σ τ c0 0 = 0 := by simp [pathWeight]

theorem pathWeight_succ (G : BArena) (σ τ : Strategy G) (c0 : Config G) (n : ℕ) :
    G.pathWeight σ τ c0 (n + 1) =
      G.pathWeight σ τ c0 n + G.w (G.play σ τ c0 n).v (G.play σ τ c0 (n + 1)).v := by
  simp [pathWeight, Finset.sum_range_succ]

/-- Pres `M`-wins from `c0` with the explicit strategy `σ` (energy
objective): against every legal Cons strategy, the energy `M + sum(π≤m)`
stays non-negative forever. -/
def PresWinsWith (G : BArena) (σ : Strategy G) (M : ℤ) (c0 : Config G) : Prop :=
  ∀ τ : Strategy G, G.ConsLegal τ → ∀ n, 0 ≤ M + G.pathWeight σ τ c0 n

/-- Pres `M`-wins from `c0`: she has a legal strategy by which she
`M`-wins. -/
def PresWins (G : BArena) (M : ℤ) (c0 : Config G) : Prop :=
  ∃ σ, G.PresLegal σ ∧ G.PresWinsWith σ M c0

/-- Cons `M`-wins from `c0`: he has a legal strategy by which, against every
legal Pres strategy, the energy `M + sum(π≤m)` is negative at some
prefix. -/
def ConsWins (G : BArena) (M : ℤ) (c0 : Config G) : Prop :=
  ∃ τ, G.ConsLegal τ ∧ ∀ σ : Strategy G, G.PresLegal σ → ∃ n, M + G.pathWeight σ τ c0 n < 0

/-- Pres `M`-wins from `c0` in the truncated game `G_n`: the
energy stays non-negative for the first `n` turns. -/
def PresWinsTrunc (G : BArena) (n : ℕ) (M : ℤ) (c0 : Config G) : Prop :=
  ∃ σ, G.PresLegal σ ∧ ∀ τ : Strategy G, G.ConsLegal τ → ∀ m ≤ n,
    0 ≤ M + G.pathWeight σ τ c0 m

/-- Cons `M`-wins from `c0` in the truncated game `G_n`. -/
def ConsWinsTrunc (G : BArena) (n : ℕ) (M : ℤ) (c0 : Config G) : Prop :=
  ∃ τ, G.ConsLegal τ ∧ ∀ σ : Strategy G, G.PresLegal σ → ∃ m ≤ n,
    M + G.pathWeight σ τ c0 m < 0

end BArena

/-- Determinacy of reachability discrete-bidding games: in every bidding
arena, for every target set of vertices and every initial configuration,
either Cons can force a visit to the target or Pres can force avoiding it
forever. This is a proved result of the reviewed literature; it is packaged
as a hypothesis of the checkpoints that need it. -/
def ReachabilityDetermined : Prop :=
  ∀ (A : BArena) (T : Finset (Fin A.N)) (c0 : BArena.Config A),
    (∃ τ, BArena.ConsLegal A τ ∧ ∀ σ : BArena.Strategy A, BArena.PresLegal A σ →
        ∃ n, (BArena.play A σ τ c0 n).v ∈ T) ∨
      (∃ σ, BArena.PresLegal A σ ∧ ∀ τ : BArena.Strategy A, BArena.ConsLegal A τ →
        ∀ n, (BArena.play A σ τ c0 n).v ∉ T)

namespace BArena

/-! ## The value-iteration recursion -/

/-- `enwin(v, B, b)`: the energy Pres needs if she bids `b` at
`⟨v, B⟩` and wins the bidding, moving to the best neighbor, given the
previous-stage values `prev`. -/
def enWinN (G : BArena) (prev : Fin G.N → Bdg → ℕ) (v : Fin G.N) (B b : Bdg) : ℕ :=
  ((G.succ v).image (fun u => Int.toNat ((prev u (Bdg.sub B b) : ℤ) - G.w v u))).min'
    (Finset.image_nonempty.mpr (G.hsucc v))

/-- `enlose(v, B, b)`: the energy Pres needs if she bids `b`
and loses the bidding (Cons trumps and moves to the worst neighbor). Only
meaningful when `B ⊕ trump(B, b) ≤ k*` (Cons can afford the trump bid). -/
def enLoseN (G : BArena) (prev : Fin G.N → Bdg → ℕ) (v : Fin G.N) (B b : Bdg) : ℕ :=
  ((G.succ v).image
    (fun u => Int.toNat ((prev u (Bdg.add B (Bdg.trump B b)) : ℤ) - G.w v u))).max'
    (Finset.image_nonempty.mpr (G.hsucc v))

/-- `ennext(v, B, b)`: the maximum of the win and lose cases
when Cons can afford to trump (`B ⊕ trump(B, b) ≤ k*`, equivalently
`< k + 1`), and only the win case otherwise. -/
def enNextN (G : BArena) (prev : Fin G.N → Bdg → ℕ) (v : Fin G.N) (B b : Bdg) : ℕ :=
  if Bdg.add B (Bdg.trump B b) ≤ kStar G
  then max (G.enWinN prev v B b) (G.enLoseN prev v B b)
  else G.enWinN prev v B b

/-- The value-iteration recursion `µ_n`: `µ_0 ≡ 0` and
`µ_{n+1}(v, B) = min_{b} ennext(v, B, b)` over the legal bids of the budget
`B` (the source text writes `b ≤ B`; the legal set excludes starred bids for
the player without the advantage, per the model's source convention). -/
def muN (G : BArena) : ℕ → Fin G.N → Bdg → ℕ
  | 0, _, _ => 0
  | n + 1, v, B =>
      ((Bdg.legalBids B).image (fun b => G.enNextN (G.muN n) v B b)).min'
        (Finset.image_nonempty.mpr (Bdg.legalBids_nonempty B))

/-- The trimming threshold of the trimmed sequence: the number of
configurations `|V|·(2k+2)` times `W`. -/
def cap (G : BArena) : ℕ := G.N * (2 * G.k + 2) * G.W

/-- The post-truncated sequence `µ̃_n`: `µ_n` while `µ_n ≤ cap`,
else `∞`. This does not feed truncated values back into the recursion;
the operator iterate used to define `mu` is `muC`. -/
def muTilde (G : BArena) (n : ℕ) (v : Fin G.N) (B : Bdg) : WithTop ℕ :=
  if G.muN n v B ≤ G.cap then (G.muN n v B : WithTop ℕ) else ⊤

/-- An a priori stabilization horizon for the recursively trimmed operator
iterate `muC` on the `N·(2k+2)` legal configurations. Each coordinate has
values in `{0, ..., cap} ∪ {∞}` and can strictly increase at most `cap + 2`
times. An unchanged iterate stays unchanged, so this bounds stabilization.
This argument does not apply to the post-truncated sequence `muTilde`. -/
def stabSteps (G : BArena) : ℕ := G.N * (2 * G.k + 2) * (G.cap + 2) + 1

theorem stabSteps_pos (G : BArena) : 0 < G.stabSteps := by
  unfold stabSteps; omega

theorem muTilde_le_cap_or_top (G : BArena) (n : ℕ) (v : Fin G.N) (B : Bdg) :
    G.muTilde n v B ≤ (G.cap : WithTop ℕ) ∨ G.muTilde n v B = ⊤ := by
  unfold muTilde
  split_ifs with h
  · exact Or.inl (WithTop.coe_le_coe.mpr h)
  · exact Or.inr rfl

end BArena

/-- Subtracting an edge weight from a possibly-infinite value: `⊤` stays `⊤`;
on finite values it is the truncated subtraction `max{m − w, 0}` used in
the recursion. -/
def subW (x : WithTop ℕ) (w : ℤ) : WithTop ℕ :=
  WithTop.recTopCoe ⊤ (fun m => ((Int.toNat ((m : ℤ) - w) : ℕ) : WithTop ℕ)) x

theorem subW_top (w : ℤ) : subW ⊤ w = ⊤ := rfl
theorem subW_coe (m : ℕ) (w : ℤ) :
    subW (m : WithTop ℕ) w = ((Int.toNat ((m : ℤ) - w) : ℕ) : WithTop ℕ) := rfl

namespace BArena

/-- `enwin` over possibly-infinite values (for the fixed-point equation). -/
def enWinT (G : BArena) (f : Fin G.N → Bdg → WithTop ℕ) (v : Fin G.N) (B b : Bdg) :
    WithTop ℕ :=
  (G.succ v).inf' (G.hsucc v) (fun u => subW (f u (Bdg.sub B b)) (G.w v u))

/-- `enlose` over possibly-infinite values. -/
def enLoseT (G : BArena) (f : Fin G.N → Bdg → WithTop ℕ) (v : Fin G.N) (B b : Bdg) :
    WithTop ℕ :=
  (G.succ v).sup' (G.hsucc v) (fun u => subW (f u (Bdg.add B (Bdg.trump B b))) (G.w v u))

/-- `ennext` over possibly-infinite values. -/
def enNextT (G : BArena) (f : Fin G.N → Bdg → WithTop ℕ) (v : Fin G.N) (B b : Bdg) :
    WithTop ℕ :=
  if Bdg.add B (Bdg.trump B b) ≤ kStar G
  then max (G.enWinT f v B b) (G.enLoseT f v B b)
  else G.enWinT f v B b

/-- The one-step value-iteration operator on `ℕ∞`-valued functions. -/
def phi (G : BArena) (f : Fin G.N → Bdg → WithTop ℕ) (v : Fin G.N) (B : Bdg) :
    WithTop ℕ :=
  (Bdg.legalBids B).inf' (Bdg.legalBids_nonempty B) (fun b => G.enNextT f v B b)

/-- Truncate a possibly-infinite energy value at `cap`, preserving infinity. -/
def trim (G : BArena) (x : WithTop ℕ) : WithTop ℕ :=
  if x ≤ (G.cap : WithTop ℕ) then x else ⊤

theorem trim_le_cap_or_top (G : BArena) (x : WithTop ℕ) :
    G.trim x ≤ (G.cap : WithTop ℕ) ∨ G.trim x = ⊤ := by
  unfold trim
  split_ifs with h
  · exact Or.inl h
  · exact Or.inr rfl

/-- Algorithm 1's recursively trimmed value iteration: `muC 0 = 0` and
`muC (n+1) = trim (phi (muC n))` pointwise. The Bellman step reads the
previous trimmed values, and `subW` keeps infinity sticky. -/
def muC (G : BArena) : ℕ → Fin G.N → Bdg → WithTop ℕ
  | 0, _, _ => 0
  | n + 1, v, B => G.trim (G.phi (G.muC n) v B)

theorem muC_le_cap_or_top (G : BArena) (n : ℕ) (v : Fin G.N) (B : Bdg) :
    G.muC n v B ≤ (G.cap : WithTop ℕ) ∨ G.muC n v B = ⊤ := by
  cases n with
  | zero => exact Or.inl (WithTop.coe_le_coe.mpr (Nat.zero_le _))
  | succ n => exact G.trim_le_cap_or_top (G.phi (G.muC n) v B)

/-- The fixed-point value `µ`: the recursively trimmed operator iterate
at the stabilization horizon, as in Algorithm 1. -/
def mu (G : BArena) (v : Fin G.N) (B : Bdg) : WithTop ℕ :=
  G.muC G.stabSteps v B

theorem mu_eq_muC (G : BArena) (v : Fin G.N) (B : Bdg) :
    G.mu v B = G.muC G.stabSteps v B := rfl

theorem mu_le_cap_or_eq_top (G : BArena) (v : Fin G.N) (B : Bdg) :
    G.mu v B ≤ (G.cap : WithTop ℕ) ∨ G.mu v B = ⊤ :=
  G.muC_le_cap_or_top G.stabSteps v B

end BArena

namespace BArena

/-! ## Threshold budgets -/

/-- The budgets with finite fixed-point energy threshold at `v`. -/
def finiteMu (G : BArena) (v : Fin G.N) : Finset Bdg :=
  (Bdg.budgetsLE (kStar G)).filter (fun B => G.mu v B ≠ ⊤)

/-- The threshold budget `Th(v)`: the minimal budget with
finite energy threshold, or `k + 1` if every budget has threshold `∞`. -/
def Th (G : BArena) (v : Fin G.N) : Bdg :=
  if h : (G.finiteMu v).Nonempty then (G.finiteMu v).min' h else kPlus G

/-- The defining property of `Th`: it is the minimal budget whose fixed-point
energy is finite, and it is `k + 1` iff no budget has finite energy. -/
theorem Th_spec (G : BArena) (v : Fin G.N) :
    (G.Th v ≤ kStar G → G.mu v (G.Th v) ≠ ⊤) ∧
    (∀ B, B ≤ kStar G → B < G.Th v → G.mu v B = ⊤) ∧
      (G.Th v = kPlus G ↔ ∀ B, B ≤ kStar G → G.mu v B = ⊤) := by
  unfold Th finiteMu
  split_ifs with h
  · have hmem := Finset.min'_mem ((Bdg.budgetsLE (kStar G)).filter fun B => G.mu v B ≠ ⊤) h
    rw [Finset.mem_filter] at hmem
    obtain ⟨hmemle, hmu⟩ := hmem
    have hk : ((Bdg.budgetsLE (kStar G)).filter fun B => G.mu v B ≠ ⊤).min' h ≤ kStar G :=
      Bdg.mem_budgetsLE.mp hmemle
    refine ⟨fun _ => hmu, ?_, ?_⟩
    · intro B hB hlt
      by_contra hne
      have hBS : B ∈ (Bdg.budgetsLE (kStar G)).filter (fun B => G.mu v B ≠ ⊤) :=
        Finset.mem_filter.mpr ⟨Bdg.mem_budgetsLE.mpr hB, hne⟩
      exact absurd (Finset.min'_le _ _ hBS) (not_le.mpr hlt)
    · constructor
      · intro heq
        have h1 : kStar G < kPlus G := kStar_lt_kPlus G
        rw [← heq] at h1
        exact absurd hk (not_le.mpr h1)
      · intro hall
        exact absurd (hall _ hk) hmu
  · push Not at h
    refine ⟨?_, ?_, ?_⟩
    · intro hle
      exact absurd hle (not_le.mpr (kStar_lt_kPlus G))
    · intro B hB _
      by_contra hne
      have hmem : B ∈ (Bdg.budgetsLE (kStar G)).filter (fun B => G.mu v B ≠ ⊤) :=
        Finset.mem_filter.mpr ⟨Bdg.mem_budgetsLE.mpr hB, hne⟩
      rw [h] at hmem
      exact Finset.notMem_empty B hmem
    · constructor
      · intro _ B hB
        by_contra hne
        have hmem : B ∈ (Bdg.budgetsLE (kStar G)).filter (fun B => G.mu v B ≠ ⊤) :=
          Finset.mem_filter.mpr ⟨Bdg.mem_budgetsLE.mpr hB, hne⟩
        rw [h] at hmem
        exact Finset.notMem_empty B hmem
      · intro _; rfl


/-- `Trim(v, B)`: whichever of `Th(v)` or `Th(v) ⊕ 0*` agrees
with `B` on the tie-breaking advantage. -/
def Trim (G : BArena) (v : Fin G.N) (B : Bdg) : Bdg :=
  if B.star == (G.Th v).star then G.Th v else Bdg.add (G.Th v) Bdg.zeroStar

/-- Budget-agnostic strategies (in the trimmed form): the bid chosen at a
history ending in `⟨v, B⟩` with `B ≥ Th(v)` depends only on `v` and
`Trim(v, B)`. -/
def IsBudgetAgnostic (G : BArena) (σ : Strategy G) : Prop :=
  ∀ (h1 h2 : List (Config G)) (v : Fin G.N) (B1 B2 : Bdg),
    h1.getLast? = some ⟨v, B1⟩ → h2.getLast? = some ⟨v, B2⟩ →
    B1 ≤ kStar G → B2 ≤ kStar G → G.Th v ≤ B1 → G.Th v ≤ B2 →
    G.Trim v B1 = G.Trim v B2 → (σ h1).1 = (σ h2).1

/-- `max_v Energy(v, Th(v))`: the largest finite energy threshold at a
threshold budget (vertices with `Th(v) = k + 1` contribute `0`). -/
def maxThEnergy (G : BArena) : ℕ :=
  Finset.univ.sup (fun v =>
    if h : G.Th v ≤ kStar G then (G.mu v (G.Th v)).untop ((G.Th_spec v).1 h) else 0)

/-- The explicit initial energy bound of the main theorem:
`(k + 1)·(W + max_v Energy(v, Th(v)))`. -/
def mainEnergyBound (G : BArena) : ℕ := (G.k + 1) * (G.W + G.maxThEnergy)

end BArena

-- END OF FIXED PART — auxiliary definitions and lemmas may be added below,

section
namespace BArena

/-- The statement of the official slot `budget_agnostic_strategy_exists`, verbatim (with the section variables it uses and its hypotheses as `∀` binders). A claim PR proves this proposition. -/
def _root_.Pool.Task.Main : Prop :=
  ∀ (G : BArena) (hdet : ReachabilityDetermined),
    ∃ σ : Strategy G, PresLegal G σ ∧ IsBudgetAgnostic G σ ∧
      ∀ (v : Fin G.N) (B : Bdg) (hB : B ≤ kStar G), G.Th v ≤ B →
        PresWinsWith G σ ((G.mainEnergyBound : ℕ) : ℤ) ⟨v, B⟩

end BArena
end

end DiscreteBidding

-- ===== pool module Pool.P0001.Basic =====
section

open DiscreteBidding DiscreteBidding.BArena

namespace Pool.P0001

theorem dbl_mod (b : Bdg) : Bdg.dbl b % 2 = b.star.toNat := by
  obtain ⟨v, s⟩ := b; cases s <;> simp [Bdg.dbl]

theorem star_iff (b : Bdg) : b.star = true ↔ Bdg.dbl b % 2 = 1 := by
  rw [dbl_mod]; cases b.star <;> simp

theorem star_eq_iff (a b : Bdg) : a.star = b.star ↔ Bdg.dbl a % 2 = Bdg.dbl b % 2 := by
  rw [dbl_mod, dbl_mod]; cases a.star <;> cases b.star <;> simp

def ofDbl (n : ℕ) : Bdg := ⟨n / 2, decide (n % 2 = 1)⟩

theorem dbl_ofDbl (n : ℕ) : Bdg.dbl (ofDbl n) = n := by
  unfold ofDbl Bdg.dbl
  by_cases h : n % 2 = 1 <;> simp [h] <;> omega

theorem dbl_trump' (B b : Bdg) : Bdg.dbl (Bdg.trump B b) =
    if Bdg.dbl B % 2 = 1 ∧ Bdg.dbl b % 2 = 0 then Bdg.dbl b else Bdg.dbl b + 1 := by
  rw [Bdg.dbl_trump, dbl_mod, dbl_mod]
  cases B.star <;> cases b.star <;> simp

theorem mem_legalBids' {B b : Bdg} : b ∈ Bdg.legalBids B ↔
    Bdg.dbl b ≤ Bdg.dbl B ∧ (Bdg.dbl b % 2 = 1 → Bdg.dbl B % 2 = 1) := by
  rw [Bdg.mem_legalBids, Bdg.le_iff_dbl, dbl_mod, dbl_mod]
  cases B.star <;> cases b.star <;> simp

theorem le_kStar (G : BArena) (B : Bdg) : B ≤ kStar G ↔ Bdg.dbl B ≤ 2 * G.k + 1 := by
  rw [Bdg.le_iff_dbl, dbl_kStar]

theorem dbl_sub_kStar (G : BArena) (B : Bdg) (h : B ≤ kStar G) :
    Bdg.dbl (Bdg.sub (kStar G) B) = 2 * G.k + 1 - Bdg.dbl B := by
  rw [Bdg.dbl_sub _ _ h, dbl_kStar]

theorem dbl_Trim (G : BArena) (v : Fin G.N) (B : Bdg) : Bdg.dbl (G.Trim v B) =
    if Bdg.dbl B % 2 = Bdg.dbl (G.Th v) % 2 then Bdg.dbl (G.Th v) else Bdg.dbl (G.Th v) + 1 := by
  unfold Trim
  have := star_eq_iff B (G.Th v)
  by_cases h : B.star = (G.Th v).star
  · have h2 : Bdg.dbl B % 2 = Bdg.dbl (G.Th v) % 2 := this.mp h
    simp [h, h2]
  · have h2 : ¬ Bdg.dbl B % 2 = Bdg.dbl (G.Th v) % 2 := fun h' => h (this.mpr h')
    simp only [h, h2, beq_iff_eq, if_false]
    rw [Bdg.dbl_add, Bdg.dbl_zeroStar]

theorem dbl_inj {a b : Bdg} : a = b ↔ Bdg.dbl a = Bdg.dbl b :=
  ⟨fun h => h ▸ rfl, fun h => Bdg.dbl_injective h⟩

end Pool.P0001
end

-- ===== pool module Pool.P0001.PartA =====
section

open DiscreteBidding DiscreteBidding.BArena

namespace Pool.P0001

section PartA
variable (G : BArena)

theorem subW_mono {x y : WithTop ℕ} (h : x ≤ y) (w : ℤ) : subW x w ≤ subW y w := by
  induction y using WithTop.recTopCoe with
  | top => rw [subW_top]; exact le_top
  | coe m =>
    induction x using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe n =>
      show WithTop.some _ ≤ WithTop.some _
      have hnm : n ≤ m := WithTop.coe_le_coe.mp h
      exact WithTop.coe_le_coe.mpr (Int.toNat_le_toNat (by omega))

theorem trim_mono {x y : WithTop ℕ} (h : x ≤ y) : G.trim x ≤ G.trim y := by
  unfold trim
  split_ifs with h1 h2 h2
  · exact h
  · exact le_top
  · exact absurd (le_trans h h2) h1
  · exact le_rfl

theorem trim_eq_of_ne_top {x : WithTop ℕ} (h : G.trim x ≠ ⊤) : G.trim x = x := by
  unfold trim at h ⊢
  split_ifs with h1
  · rfl
  · rw [if_neg h1] at h; exact absurd rfl h

theorem phi_mono {f g : Fin G.N → Bdg → WithTop ℕ} (h : ∀ u B, f u B ≤ g u B)
    (v : Fin G.N) (B : Bdg) : G.phi f v B ≤ G.phi g v B := by
  unfold phi
  refine Finset.le_inf' _ _ (fun b hb => le_trans (Finset.inf'_le _ hb) ?_)
  have hwin : G.enWinT f v B b ≤ G.enWinT g v B b := by
    unfold enWinT
    exact Finset.le_inf' _ _ (fun u hu => le_trans (Finset.inf'_le _ hu) (subW_mono (h _ _) _))
  have hlose : G.enLoseT f v B b ≤ G.enLoseT g v B b := by
    unfold enLoseT
    exact Finset.sup'_le _ _ (fun u hu => le_trans (subW_mono (h _ _) _)
      (Finset.le_sup' (fun u => subW (g u (Bdg.add B (Bdg.trump B b))) (G.w v u)) hu))
  unfold enNextT
  split_ifs
  · exact max_le_max hwin hlose
  · exact hwin

theorem muC_succ (n : ℕ) (v : Fin G.N) (B : Bdg) :
    G.muC (n + 1) v B = G.trim (G.phi (G.muC n) v B) := rfl

theorem muC_le_succ (n : ℕ) : ∀ v B, G.muC n v B ≤ G.muC (n + 1) v B := by
  induction n with
  | zero => intro v B; exact zero_le
  | succ n ih =>
    intro v B
    rw [muC_succ, muC_succ]
    exact trim_mono G (phi_mono G ih v B)

theorem muC_mono {m n : ℕ} (h : m ≤ n) (v : Fin G.N) (B : Bdg) :
    G.muC m v B ≤ G.muC n v B := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h' | h'
    · exact le_trans (ih (by omega)) (muC_le_succ G n v B)
    · rw [show m = n + 1 by omega]

/-- `phi` at budgets `≤ k*` only reads values at budgets `≤ k*`. -/
theorem phi_congr {f g : Fin G.N → Bdg → WithTop ℕ}
    (h : ∀ u B, B ≤ kStar G → f u B = g u B) (v : Fin G.N) (B : Bdg) (hB : B ≤ kStar G) :
    G.phi f v B = G.phi g v B := by
  unfold phi
  refine Finset.inf'_congr _ rfl (fun b hb => ?_)
  have hbl := (mem_legalBids'.mp hb).1
  have hk := (le_kStar G B).mp hB
  have hsub : Bdg.sub B b ≤ kStar G := by
    rw [le_kStar, Bdg.dbl_sub _ _ hbl]; omega
  have hwin : G.enWinT f v B b = G.enWinT g v B b := by
    unfold enWinT
    exact Finset.inf'_congr _ rfl (fun u _ => by rw [h u _ hsub])
  unfold enNextT
  split_ifs with hc
  · congr 1
    unfold enLoseT
    exact Finset.sup'_congr _ rfl (fun u _ => by rw [h u _ hc])
  · exact hwin

/-- Stability of the iterate at step `n` on budgets `≤ k*`. -/
def Stable (n : ℕ) : Prop := ∀ v B, B ≤ kStar G → G.muC n v B = G.muC (n + 1) v B

theorem stable_succ {n : ℕ} (h : Stable G n) : Stable G (n + 1) := by
  intro v B hB
  rw [muC_succ, muC_succ (n := n + 1)]
  rw [phi_congr G h v B hB]

theorem stable_of_le {m n : ℕ} (hmn : m ≤ n) (h : Stable G m) : Stable G n := by
  induction n with
  | zero => rwa [Nat.le_zero.mp hmn] at h
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h' | h'
    · exact stable_succ G (ih (by omega))
    · rwa [show n + 1 = m by omega]

/-- Rank of a value in `{0, …, cap} ∪ {⊤}`. -/
def rk (x : WithTop ℕ) : ℕ := WithTop.recTopCoe (G.cap + 1) id x

theorem rk_top : rk G ⊤ = G.cap + 1 := rfl
theorem rk_coe (a : ℕ) : rk G (a : WithTop ℕ) = a := rfl

theorem rk_le (x : WithTop ℕ) (hx : x ≤ (G.cap : WithTop ℕ) ∨ x = ⊤) : rk G x ≤ G.cap + 1 := by
  induction x using WithTop.recTopCoe with
  | top => rw [rk_top]
  | coe a =>
    show a ≤ _
    rcases hx with hx | hx
    · rw [Nat.cast_withTop] at hx; have := WithTop.coe_le_coe.mp hx; omega
    · exact absurd hx WithTop.coe_ne_top

theorem rk_mono {x y : WithTop ℕ} (hx : x ≤ (G.cap : WithTop ℕ) ∨ x = ⊤) (h : x ≤ y) :
    rk G x ≤ rk G y := by
  induction y using WithTop.recTopCoe with
  | top => rw [rk_top]; exact rk_le G x hx
  | coe b =>
    induction x using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe a => show a ≤ b; exact WithTop.coe_le_coe.mp h

theorem rk_strict {x y : WithTop ℕ} (hx : x ≤ (G.cap : WithTop ℕ) ∨ x = ⊤) (h : x < y) :
    rk G x < rk G y := by
  induction y using WithTop.recTopCoe with
  | top =>
    rw [rk_top]
    induction x using WithTop.recTopCoe with
    | top => exact absurd h (lt_irrefl _)
    | coe a =>
      show a < _
      rcases hx with hx | hx
      · rw [Nat.cast_withTop] at hx; have := WithTop.coe_le_coe.mp hx; omega
      · exact absurd hx WithTop.coe_ne_top
  | coe b =>
    induction x using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe a => show a < b; exact WithTop.coe_lt_coe.mp h

/-- The potential: sum of ranks over the configurations with budget `≤ k*`. -/
def pot (n : ℕ) : ℕ :=
  ∑ v : Fin G.N, ∑ B ∈ Bdg.budgetsLE (kStar G), rk G (G.muC n v B)

theorem card_budgetsLE_kStar : (Bdg.budgetsLE (kStar G)).card ≤ 2 * G.k + 2 := by
  unfold Bdg.budgetsLE
  refine le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_image_le ?_)
  rw [Finset.card_product, Finset.card_range]
  have : ({false, true} : Finset Bool).card = 2 := by decide
  rw [this]; simp [kStar]; ring_nf; omega

theorem pot_le (n : ℕ) : pot G n ≤ G.N * (2 * G.k + 2) * (G.cap + 1) := by
  unfold pot
  calc ∑ v : Fin G.N, ∑ B ∈ Bdg.budgetsLE (kStar G), rk G (G.muC n v B)
      ≤ ∑ _v : Fin G.N, ∑ _B ∈ Bdg.budgetsLE (kStar G), (G.cap + 1) := by
        refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun B _ => ?_))
        exact rk_le G _ (G.muC_le_cap_or_top n v B)
    _ = G.N * ((Bdg.budgetsLE (kStar G)).card * (G.cap + 1)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ G.N * ((2 * G.k + 2) * (G.cap + 1)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_budgetsLE_kStar G))
    _ = G.N * (2 * G.k + 2) * (G.cap + 1) := by ring

theorem pot_lt (n : ℕ) (h : ¬ Stable G n) : pot G n < pot G (n + 1) := by
  unfold Stable at h
  push Not at h
  obtain ⟨v, B, hB, hne⟩ := h
  have hlt : G.muC n v B < G.muC (n + 1) v B := lt_of_le_of_ne (muC_le_succ G n v B) hne
  unfold pot
  refine Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum (fun B' _ => ?_)) ⟨v, Finset.mem_univ _, ?_⟩
  · exact rk_mono G (G.muC_le_cap_or_top n u B') (muC_le_succ G n u B')
  · refine Finset.sum_lt_sum (fun B' _ => ?_) ⟨B, Bdg.mem_budgetsLE.mpr hB, ?_⟩
    · exact rk_mono G (G.muC_le_cap_or_top n v B') (muC_le_succ G n v B')
    · exact rk_strict G (G.muC_le_cap_or_top n v B) hlt

theorem stable_stabSteps : Stable G G.stabSteps := by
  by_contra hS
  have hall : ∀ n, n ≤ G.stabSteps → ¬ Stable G n := fun n hn hs => hS (stable_of_le G hn hs)
  have hgrow : ∀ n, n ≤ G.stabSteps + 1 → n ≤ pot G n := by
    intro n hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := pot_lt G n (hall n (by omega))
      have := ih (by omega)
      omega
  have h1 := hgrow (G.stabSteps + 1) le_rfl
  have h2 := pot_le G (G.stabSteps + 1)
  have h3 : G.N * (2 * G.k + 2) * (G.cap + 1) < G.stabSteps + 1 := by
    unfold stabSteps
    have : G.N * (2 * G.k + 2) * (G.cap + 1) ≤ G.N * (2 * G.k + 2) * (G.cap + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  omega

theorem fix_mu (v : Fin G.N) (B : Bdg) (hB : B ≤ kStar G) (hne : G.mu v B ≠ ⊤) :
    G.phi G.mu v B ≤ G.mu v B := by
  have hs := stable_stabSteps G v B hB
  rw [mu_eq_muC] at hne ⊢
  rw [hs, muC_succ] at hne ⊢
  rw [trim_eq_of_ne_top G hne]
  rfl

/-- Bid transfer from a smaller budget to a larger one. -/
theorem bid_shift {B1 B2 b : Bdg} (h12 : Bdg.dbl B1 ≤ Bdg.dbl B2) (hb : b ∈ Bdg.legalBids B1) :
    ∃ b' ∈ Bdg.legalBids B2, Bdg.dbl B1 - Bdg.dbl b ≤ Bdg.dbl B2 - Bdg.dbl b' ∧
      Bdg.dbl b ≤ Bdg.dbl B1 ∧ Bdg.dbl b' ≤ Bdg.dbl B2 ∧
      Bdg.dbl (Bdg.add B1 (Bdg.trump B1 b)) ≤ Bdg.dbl (Bdg.add B2 (Bdg.trump B2 b')) := by
  have hbl := mem_legalBids'.mp hb
  refine ⟨ofDbl (if Bdg.dbl B2 % 2 = 0 ∧ Bdg.dbl b % 2 = 1 then Bdg.dbl b + 1 else Bdg.dbl b),
    ?_, ?_⟩
  · rw [mem_legalBids', dbl_ofDbl]
    split_ifs <;> omega
  · rw [Bdg.dbl_add, Bdg.dbl_add, dbl_trump', dbl_trump', dbl_ofDbl]
    split_ifs <;> omega

theorem phi_anti {f : Fin G.N → Bdg → WithTop ℕ}
    (hf : ∀ u B1 B2, B1 ≤ B2 → B2 ≤ kStar G → f u B2 ≤ f u B1)
    (v : Fin G.N) (B1 B2 : Bdg) (h12 : B1 ≤ B2) (hB2 : B2 ≤ kStar G) :
    G.phi f v B2 ≤ G.phi f v B1 := by
  have h12d := (Bdg.le_iff_dbl _ _).mp h12
  have hk := (le_kStar G _).mp hB2
  unfold phi
  refine Finset.le_inf' _ _ (fun b hb => ?_)
  obtain ⟨b', hb', hw, hbB1, hbB2, hl⟩ := bid_shift h12d hb
  refine le_trans (Finset.inf'_le _ hb') ?_
  have hs1 := Bdg.dbl_sub B1 b hbB1
  have hs2 := Bdg.dbl_sub B2 b' hbB2
  have hwin : G.enWinT f v B2 b' ≤ G.enWinT f v B1 b := by
    unfold enWinT
    refine Finset.le_inf' _ _ (fun u hu => le_trans (Finset.inf'_le _ hu) (subW_mono ?_ _))
    exact hf u _ _ ((Bdg.le_iff_dbl _ _).mpr (by omega)) ((le_kStar G _).mpr (by omega))
  unfold enNextT
  by_cases hc2 : Bdg.add B2 (Bdg.trump B2 b') ≤ kStar G
  · have hc2d := (le_kStar G _).mp hc2
    have hc1 : Bdg.add B1 (Bdg.trump B1 b) ≤ kStar G := (le_kStar G _).mpr (by omega)
    rw [if_pos hc2, if_pos hc1]
    refine max_le_max hwin ?_
    unfold enLoseT
    refine Finset.sup'_le _ _ (fun u hu => le_trans (subW_mono ?_ _)
      (Finset.le_sup' (fun u => subW (f u (Bdg.add B1 (Bdg.trump B1 b))) (G.w v u)) hu))
    exact hf u _ _ ((Bdg.le_iff_dbl _ _).mpr hl) hc2
  · rw [if_neg hc2]
    refine le_trans hwin ?_
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

theorem muC_anti (n : ℕ) : ∀ u B1 B2, B1 ≤ B2 → B2 ≤ kStar G → G.muC n u B2 ≤ G.muC n u B1 := by
  induction n with
  | zero => intro u B1 B2 _ _; exact le_rfl
  | succ n ih =>
    intro u B1 B2 h12 hB2
    rw [muC_succ, muC_succ]
    exact trim_mono G (phi_anti G ih u B1 B2 h12 hB2)

theorem mono_mu (v : Fin G.N) (B1 B2 : Bdg) (h12 : B1 ≤ B2) (hB2 : B2 ≤ kStar G) :
    G.mu v B2 ≤ G.mu v B1 := muC_anti G _ v B1 B2 h12 hB2

end PartA

end Pool.P0001
end

-- ===== pool module Pool.P0001.PartB =====
section

open DiscreteBidding DiscreteBidding.BArena

namespace Pool.P0001

/-- Fixed-point inequality for `mu` on finite values. -/
def FixProp (G : BArena) : Prop :=
  ∀ v B, B ≤ kStar G → G.mu v B ≠ ⊤ → G.phi G.mu v B ≤ G.mu v B

/-- Antitonicity of `mu` in the budget on `[0, k*]`. -/
def MonoProp (G : BArena) : Prop :=
  ∀ v B1 B2, B1 ≤ B2 → B2 ≤ kStar G → G.mu v B2 ≤ G.mu v B1

section PartB
variable (G : BArena)

noncomputable def optBid (v : Fin G.N) (T : Bdg) : Bdg :=
  Classical.choose (Finset.exists_mem_eq_inf' (Bdg.legalBids_nonempty T)
    (fun b => G.enNextT G.mu v T b))

theorem optBid_spec (v : Fin G.N) (T : Bdg) :
    optBid G v T ∈ Bdg.legalBids T ∧ G.phi G.mu v T = G.enNextT G.mu v T (optBid G v T) :=
  Classical.choose_spec (Finset.exists_mem_eq_inf' (Bdg.legalBids_nonempty T)
    (fun b => G.enNextT G.mu v T b))

noncomputable def optMove (v : Fin G.N) (T : Bdg) : Fin G.N :=
  Classical.choose (Finset.exists_mem_eq_inf' (G.hsucc v)
    (fun u => subW (G.mu u (Bdg.sub T (optBid G v T))) (G.w v u)))

theorem optMove_spec (v : Fin G.N) (T : Bdg) :
    optMove G v T ∈ G.succ v ∧ G.enWinT G.mu v T (optBid G v T) =
      subW (G.mu (optMove G v T) (Bdg.sub T (optBid G v T))) (G.w v (optMove G v T)) :=
  Classical.choose_spec (Finset.exists_mem_eq_inf' (G.hsucc v)
    (fun u => subW (G.mu u (Bdg.sub T (optBid G v T))) (G.w v u)))

/-- The budget-agnostic strategy: play the optimal action of `⟨v, Trim v B⟩`. -/
noncomputable def strat : Strategy G := fun h =>
  match h.getLast? with
  | none => (Bdg.zero, ⟨0, G.hN⟩)
  | some c =>
    if G.Th c.v ≤ c.B ∧ c.B ≤ kStar G then
      (optBid G c.v (G.Trim c.v c.B), optMove G c.v (G.Trim c.v c.B))
    else (Bdg.zero, (G.hsucc c.v).choose)

theorem strat_of_last (h : List (Config G)) (c : Config G) (hc : h.getLast? = some c) :
    strat G h = if G.Th c.v ≤ c.B ∧ c.B ≤ kStar G then
      (optBid G c.v (G.Trim c.v c.B), optMove G c.v (G.Trim c.v c.B))
    else (Bdg.zero, (G.hsucc c.v).choose) := by
  unfold strat; rw [hc]

theorem strat_good (c : Config G) (h1 : G.Th c.v ≤ c.B) (h2 : c.B ≤ kStar G)
    (h : List (Config G)) (hc : h.getLast? = some c) :
    strat G h = (optBid G c.v (G.Trim c.v c.B), optMove G c.v (G.Trim c.v c.B)) := by
  rw [strat_of_last G h c hc, if_pos ⟨h1, h2⟩]

/-- Arithmetic facts about `Trim`. -/
theorem trim_facts (v : Fin G.N) (B : Bdg) (h : G.Th v ≤ B) :
    (Bdg.dbl (G.Trim v B) = Bdg.dbl (G.Th v) ∨ Bdg.dbl (G.Trim v B) = Bdg.dbl (G.Th v) + 1) ∧
    Bdg.dbl (G.Trim v B) % 2 = Bdg.dbl B % 2 ∧
    Bdg.dbl (G.Th v) ≤ Bdg.dbl (G.Trim v B) ∧ Bdg.dbl (G.Trim v B) ≤ Bdg.dbl B := by
  rw [Bdg.le_iff_dbl] at h
  rw [dbl_Trim]
  split_ifs with hp <;> omega

theorem strat_legal : G.PresLegal (strat G) := by
  intro h c hc
  rw [strat_of_last G h c hc]
  split_ifs with hcond
  · obtain ⟨h1, h2⟩ := hcond
    have hf := trim_facts G c.v c.B h1
    have hb := (mem_legalBids'.mp (optBid_spec G c.v (G.Trim c.v c.B)).1)
    refine ⟨?_, ?_, (optMove_spec G c.v _).1⟩
    · dsimp only; rw [Bdg.le_iff_dbl]; omega
    · dsimp only; intro hs
      rw [star_iff] at hs ⊢
      omega
  · refine ⟨?_, ?_, (G.hsucc c.v).choose_spec⟩
    · rw [Bdg.le_iff_dbl, Bdg.dbl_zero]; omega
    · simp [Bdg.zero]

theorem strat_agnostic : G.IsBudgetAgnostic (strat G) := by
  intro h1 h2 v B1 B2 hl1 hl2 hk1 hk2 ht1 ht2 htr
  rw [strat_good G ⟨v, B1⟩ ht1 hk1 h1 hl1, strat_good G ⟨v, B2⟩ ht2 hk2 h2 hl2]
  simp only
  rw [htr]

theorem mu_trim_bound (hmono : MonoProp G) (v : Fin G.N) (B : Bdg) (h1 : G.Th v ≤ B)
    (h2 : B ≤ kStar G) :
    ∃ p : ℕ, G.mu v (G.Trim v B) = (p : WithTop ℕ) ∧ p ≤ G.maxThEnergy := by
  have hf := trim_facts G v B h1
  have hThk : G.Th v ≤ kStar G := le_trans h1 h2
  have hfin := (G.Th_spec v).1 hThk
  have hle : G.mu v (G.Trim v B) ≤ G.mu v (G.Th v) :=
    hmono v _ _ (by rw [Bdg.le_iff_dbl]; omega) (by rw [Bdg.le_iff_dbl] at h2 ⊢; omega)
  have hsup : (G.mu v (G.Th v)).untop hfin ≤ G.maxThEnergy := by
    have := Finset.le_sup (f := fun v => if h : G.Th v ≤ kStar G then
      (G.mu v (G.Th v)).untop ((G.Th_spec v).1 h) else 0) (Finset.mem_univ v)
    simp only [dif_pos hThk] at this
    exact this
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top hfin hle)
  refine ⟨p, hp.symm, ?_⟩
  have : (p : WithTop ℕ) ≤ ((G.mu v (G.Th v)).untop hfin : WithTop ℕ) := by
    simp only [Nat.cast_withTop]; rw [WithTop.coe_untop, hp]; exact hle
  exact le_trans (WithTop.coe_le_coe.mp this) hsup

theorem step (hfix : FixProp G) (hmono : MonoProp G) (c : Config G) (h1 : G.Th c.v ≤ c.B)
    (h2 : c.B ≤ kStar G) (a2 : Bdg × Fin G.N) (ha2b : a2.1 ≤ Bdg.sub (kStar G) c.B)
    (ha2s : a2.1.star = true → (!c.B.star) = true) (ha2v : a2.2 ∈ G.succ c.v) (c' : Config G)
    (hc' : c' = G.trans c (optBid G c.v (G.Trim c.v c.B), optMove G c.v (G.Trim c.v c.B)) a2) :
    ∃ T' : Bdg, G.Th c'.v ≤ T' ∧ Bdg.dbl T' ≤ Bdg.dbl c'.B ∧ Bdg.dbl c'.B ≤ 2 * G.k + 1 ∧
      G.mu c'.v T' ≠ ⊤ ∧ subW (G.mu c'.v T') (G.w c.v c'.v) ≤ G.mu c.v (G.Trim c.v c.B) ∧
      Bdg.dbl c.B - Bdg.dbl (G.Trim c.v c.B) ≤ Bdg.dbl c'.B - Bdg.dbl T' := by
  have hf := trim_facts G c.v c.B h1
  generalize hT : G.Trim c.v c.B = T at hf hc' ⊢
  generalize hb : optBid G c.v T = b at hc'
  have hbl := mem_legalBids'.mp (hb ▸ (optBid_spec G c.v T).1)
  have hk2 := (le_kStar G c.B).mp h2
  have hTk : T ≤ kStar G := (le_kStar G T).mpr (by omega)
  obtain ⟨p, hp, -⟩ := mu_trim_bound G hmono c.v c.B h1 h2
  rw [hT] at hp
  have hfinT : G.mu c.v T ≠ ⊤ := by rw [hp]; exact WithTop.coe_ne_top
  have hphi : G.enNextT G.mu c.v T b ≤ G.mu c.v T := by
    rw [← hb, ← (optBid_spec G c.v T).2]; exact hfix _ _ hTk hfinT
  have hfin_of : ∀ x : WithTop ℕ, ∀ w : ℤ, subW x w ≤ G.mu c.v T → x ≠ ⊤ := by
    intro x w hx hxt; rw [hxt, subW_top] at hx; exact hfinT (top_le_iff.mp hx)
  have hth_of : ∀ u T', T' ≤ kStar G → G.mu u T' ≠ ⊤ → G.Th u ≤ T' := by
    intro u T' hk hne; by_contra hlt; push Not at hlt; exact hne ((G.Th_spec u).2.1 T' hk hlt)
  unfold BArena.trans at hc'
  by_cases hw : Bdg.presWinsBid c.B b a2.1 = true
  · rw [if_pos hw] at hc'
    subst hc'
    have hsub := Bdg.dbl_sub T b hbl.1
    have hsubB := Bdg.dbl_sub c.B b (by omega)
    have hwin : G.enWinT G.mu c.v T b ≤ G.enNextT G.mu c.v T b := by
      unfold enNextT; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hms := (optMove_spec G c.v T).2
    rw [hb] at hms
    have hx := le_trans (le_trans (le_of_eq hms.symm) hwin) hphi
    have hne := hfin_of _ _ hx
    refine ⟨Bdg.sub T b, hth_of _ _ ((le_kStar G _).mpr (by omega)) hne, ?_, ?_, hne, hx, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
  · rw [if_neg hw] at hc'
    subst hc'
    have hlt : Bdg.dbl b ≤ Bdg.dbl a2.1 ∧
        (Bdg.dbl b < Bdg.dbl a2.1 ∨ (Bdg.dbl b = Bdg.dbl a2.1 ∧ c.B.star = true)) := by
      unfold Bdg.presWinsBid at hw
      split_ifs at hw with h3 h4
      · simp at hw
      · rw [Bdg.lt_iff_dbl] at h3 h4; omega
      · rw [Bdg.lt_iff_dbl] at h3 h4
        exact ⟨by omega, Or.inr ⟨by omega, by simpa using hw⟩⟩
    have hcons := dbl_sub_kStar G c.B h2
    have ha2 := Bdg.le_iff_dbl _ _ |>.mp ha2b
    have htr : Bdg.dbl (Bdg.trump T b) ≤ Bdg.dbl a2.1 := by
      rw [dbl_trump']
      rcases hlt.2 with h | ⟨h, hs⟩
      · split_ifs <;> omega
      · have hs2 : a2.1.star = false := by
          cases h' : a2.1.star
          · rfl
          · have := ha2s h'; simp [hs] at this
        rw [star_iff] at hs
        have : Bdg.dbl a2.1 % 2 = 0 := by
          have := dbl_mod a2.1; rw [hs2] at this; simpa using this
        rw [if_pos (by omega)]; omega
    have hadd := Bdg.dbl_add T (Bdg.trump T b)
    have haddB := Bdg.dbl_add c.B a2.1
    have hcond : Bdg.add T (Bdg.trump T b) ≤ kStar G := (le_kStar G _).mpr (by omega)
    have hlose : subW (G.mu a2.2 (Bdg.add T (Bdg.trump T b))) (G.w c.v a2.2) ≤
        G.enNextT G.mu c.v T b := by
      unfold enNextT; rw [if_pos hcond]
      refine le_trans ?_ (le_max_right _ _)
      exact Finset.le_sup' (fun u => subW (G.mu u (Bdg.add T (Bdg.trump T b))) (G.w c.v u)) ha2v
    have hx := le_trans hlose hphi
    have hne := hfin_of _ _ hx
    refine ⟨Bdg.add T (Bdg.trump T b), hth_of _ _ hcond hne, ?_, ?_, hne, hx, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega

/-- The surplus level of a configuration. -/
def lev (c : Config G) : ℕ := (Bdg.dbl c.B - Bdg.dbl (G.Trim c.v c.B)) / 2

theorem level_arith (th t' b' t'' s : ℕ) (h1 : th ≤ t') (h2 : t' ≤ b')
    (h3 : t'' = th ∨ t'' = th + 1) (h4 : t'' % 2 = b' % 2) (h5 : th ≤ t'')
    (hs : s % 2 = 0) (h6 : s ≤ b' - t') :
    (b' - t'' = s ∧ t' ≤ t'') ∨ s + 2 ≤ b' - t'' := by
  omega

theorem main_of_fix_mono (hfix : FixProp G) (hmono : MonoProp G) :
    ∃ σ : Strategy G, PresLegal G σ ∧ IsBudgetAgnostic G σ ∧
      ∀ (v : Fin G.N) (B : Bdg) (_ : B ≤ kStar G), G.Th v ≤ B →
        PresWinsWith G σ ((G.mainEnergyBound : ℕ) : ℤ) ⟨v, B⟩ := by
  refine ⟨strat G, strat_legal G, strat_agnostic G, ?_⟩
  intro v0 B0 hB0 hTh0 τ hτ
  set K : ℤ := (G.W : ℤ) + G.maxThEnergy with hKdef
  have hK : 0 ≤ K := by positivity
  set P := G.play (strat G) τ ⟨v0, B0⟩ with hP
  have hMB : ((G.mainEnergyBound : ℕ) : ℤ) = ((G.k : ℤ) + 1) * K := by
    unfold mainEnergyBound; push_cast; ring
  have inv : ∀ n, G.Th (P n).v ≤ (P n).B ∧ (P n).B ≤ kStar G ∧
      ∃ p : ℕ, G.mu (P n).v (G.Trim (P n).v (P n).B) = p ∧
        (p : ℤ) + K * ((G.k : ℤ) - (lev G (P n) : ℤ)) ≤
          ((G.mainEnergyBound : ℕ) : ℤ) + G.pathWeight (strat G) τ ⟨v0, B0⟩ n := by
    intro n
    induction n with
    | zero =>
      have h0 : P 0 = ⟨v0, B0⟩ := rfl
      rw [h0]
      refine ⟨hTh0, hB0, ?_⟩
      obtain ⟨p, hp, hpE⟩ := mu_trim_bound G hmono v0 B0 hTh0 hB0
      refine ⟨p, hp, ?_⟩
      rw [pathWeight_zero, hMB]
      have hpE' : (p : ℤ) ≤ G.maxThEnergy := by exact_mod_cast hpE
      have hl : (0 : ℤ) ≤ (lev G ⟨v0, B0⟩ : ℤ) := by positivity
      nlinarith
    | succ n ih =>
      obtain ⟨h1, h2, p, hp, he⟩ := ih
      have hlast := G.hist_getLast (strat G) τ ⟨v0, B0⟩ n
      have hσ := strat_good G (P n) h1 h2 _ hlast
      obtain ⟨hb2, hs2, hv2⟩ := hτ _ _ hlast
      have hplay : P (n + 1) = G.trans (P n)
          (optBid G (P n).v (G.Trim (P n).v (P n).B), optMove G (P n).v (G.Trim (P n).v (P n).B))
          (τ (G.hist (strat G) τ ⟨v0, B0⟩ n)) := by
        rw [hP, play_succ, ← hσ]
      obtain ⟨T', hT'1, hT'2, hT'3, hT'4, hT'5, hT'6⟩ :=
        step G hfix hmono (P n) h1 h2 _ hb2 hs2 hv2 (P (n + 1)) hplay
      have hT'1d := (Bdg.le_iff_dbl _ _).mp hT'1
      have hTh' : G.Th (P (n + 1)).v ≤ (P (n + 1)).B := (Bdg.le_iff_dbl _ _).mpr (by omega)
      have hk' : (P (n + 1)).B ≤ kStar G := (le_kStar G _).mpr hT'3
      refine ⟨hTh', hk', ?_⟩
      obtain ⟨p', hp', hp'E⟩ := mu_trim_bound G hmono _ _ hTh' hk'
      refine ⟨p', hp', ?_⟩
      obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hT'4
      rw [← hq, hp] at hT'5
      have hT'5' : ((Int.toNat ((q : ℤ) - G.w (P n).v (P (n + 1)).v) : ℕ) : WithTop ℕ) ≤
          (p : WithTop ℕ) := hT'5
      have hq' : (q : ℤ) - G.w (P n).v (P (n + 1)).v ≤ p := by
        have h := WithTop.coe_le_coe.mp hT'5'
        have := Int.self_le_toNat ((q : ℤ) - G.w (P n).v (P (n + 1)).v)
        have h' : (((q : ℤ) - G.w (P n).v (P (n + 1)).v).toNat : ℤ) ≤ p := by exact_mod_cast h
        linarith
      have hwW : -(G.W : ℤ) ≤ G.w (P n).v (P (n + 1)).v :=
        neg_le_of_abs_le (G.hw _ _)
      rw [pathWeight_succ, ← hP]
      have hf := trim_facts G _ _ h1
      have hf' := trim_facts G _ _ hTh'
      have hpE' : (p' : ℤ) ≤ G.maxThEnergy := by exact_mod_cast hp'E
      have hp0 : (0 : ℤ) ≤ p := by positivity
      have hlk : lev G (P (n + 1)) ≤ G.k := by unfold lev; omega
      rcases level_arith _ _ _ _ _ hT'1d hT'2 hf'.1 hf'.2.1 hf'.2.2.1
          (by omega : (Bdg.dbl (P n).B - Bdg.dbl (G.Trim (P n).v (P n).B)) % 2 = 0) hT'6 with
        ⟨hs, htt⟩ | hs
      · have hle : G.mu (P (n + 1)).v (G.Trim (P (n + 1)).v (P (n + 1)).B) ≤
            G.mu (P (n + 1)).v T' :=
          hmono _ _ _ ((Bdg.le_iff_dbl _ _).mpr htt) ((le_kStar G _).mpr (by omega))
        rw [hp', ← hq] at hle
        have hpq : (p' : ℤ) ≤ q := by exact_mod_cast WithTop.coe_le_coe.mp hle
        have hlev : lev G (P (n + 1)) = lev G (P n) := by unfold lev; omega
        rw [hlev]
        linarith
      · have hlev : lev G (P n) + 1 ≤ lev G (P (n + 1)) := by unfold lev; omega
        have hd : (0 : ℤ) ≤ (lev G (P (n + 1)) : ℤ) - lev G (P n) - 1 := by
          have : ((lev G (P n) + 1 : ℕ) : ℤ) ≤ (lev G (P (n + 1)) : ℤ) := by exact_mod_cast hlev
          push_cast at this; linarith
        nlinarith [mul_nonneg hK hd]
  intro n
  obtain ⟨h1, h2, p, -, hp⟩ := inv n
  have hf := trim_facts G _ _ h1
  have hlk : lev G (P n) ≤ G.k := by
    have := (le_kStar G _).mp h2; unfold lev; omega
  have hd : (0 : ℤ) ≤ (G.k : ℤ) - lev G (P n) := by
    have : ((lev G (P n) : ℕ) : ℤ) ≤ (G.k : ℤ) := by exact_mod_cast hlk
    linarith
  have hp0 : (0 : ℤ) ≤ p := by positivity
  nlinarith [mul_nonneg hK hd]

end PartB

end Pool.P0001
end

-- ===== pool module Pool.P0001.Main =====
section

open DiscreteBidding DiscreteBidding.BArena

namespace Pool.P0001

/-- Assembly: the fixed-point inequality `fix_mu` and the antitonicity `mono_mu` of `mu`
give the hypotheses of `main_of_fix_mono`. The hypothesis `hdet` is not used. -/
theorem main : Pool.Task.Main := by
  intro G _
  exact main_of_fix_mono G (fun v B hB hne => fix_mu G v B hB hne)
    (fun v B1 B2 h12 hB2 => mono_mu G v B1 B2 h12 hB2)

end Pool.P0001
end

-- ===== pool module Pool.P0001.Statement =====
section

namespace Pool.P0001

/-- The official slot theorem `budget_agnostic_strategy_exists`: its statement is exactly
`Pool.Task.Main`. -/
 theorem budget_agnostic_strategy_exists : Pool.Task.Main := main

end Pool.P0001
end

namespace DiscreteBidding
-- but the fixed part above and the main-theorem statement must not be modified.

namespace BArena

-- @[checkpoint c8 difficulty=hard]
/-- The main theorem: there is a legal, budget-agnostic Pres strategy that
`M`-wins from every configuration `⟨v, B⟩` with `B ≥ Th(v)`, with the
explicit initial energy `M = (k + 1)·(W + max_v Energy(v, Th(v)))` (the
fixed-point energy `µ` at the threshold budget). Determinacy of
reachability discrete-bidding games is given as the hypothesis `hdet`. -/
theorem budget_agnostic_strategy_exists (G : BArena) (hdet : ReachabilityDetermined) :
    ∃ σ : Strategy G, PresLegal G σ ∧ IsBudgetAgnostic G σ ∧
      ∀ (v : Fin G.N) (B : Bdg) (hB : B ≤ kStar G), G.Th v ≤ B →
        PresWinsWith G σ ((G.mainEnergyBound : ℕ) : ℤ) ⟨v, B⟩ := by
  -- CHECKPOINT budget_agnostic_strategy_exists BEGIN
  first | exact Pool.P0001.budget_agnostic_strategy_exists | (apply Pool.P0001.budget_agnostic_strategy_exists <;> assumption)
  -- CHECKPOINT budget_agnostic_strategy_exists END

end BArena

end DiscreteBidding
