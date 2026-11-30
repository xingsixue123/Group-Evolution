import Mathlib

/-!
# Binary error-correcting codes of length 24 and minimum distance 10 — fixed definition layer

A **binary error-correcting code** of length 24 and minimum Hamming
distance 10 is a set `S` of 24-bit words such that every two distinct
codewords differ in at least 10 coordinates. The largest possible size is
`A(24,10)`, known only to lie in `136 ≤ A(24,10) ≤ 268` (see
`instruction.md` for references).

Words are functions `Fin 24 → Fin 2`; `hammingDist x y` (mathlib) counts
the coordinates on which `x` and `y` differ. `MinDist10 S` below says the
code `S` has minimum distance at least 10.

Everything from the top of this file down to the line
`-- END OF FIXED PART` is part of the problem statement. The judge checks
it verbatim; do not edit, move, or delete it. Your work (auxiliary
definitions, lemmas, the codeword table, and the proofs of the claims)
goes below the mark.
-/

/-- `MinDist10 S` says that `S ⊆ {0,1}^24` is a **binary code of length 24
and minimum distance 10**: any two distinct codewords `x y ∈ S` differ in
at least 10 coordinates (`10 ≤ hammingDist x y`).

A proof of `MinDist10 S` together with `m ≤ S.card` certifies
`A(24,10) ≥ m`; a proof that every `S` with `MinDist10 S` has
`S.card ≤ k` certifies `A(24,10) ≤ k`.

Marked `@[reducible]` so that decidable instances for concrete codes are
found by typeclass resolution (`by native_decide` can check concrete
codes directly). -/
@[reducible]
def MinDist10 (S : Finset (Fin 24 → Fin 2)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 10 ≤ hammingDist x y

-- END OF FIXED PART

section

/-- The official claim `submission_construction` with its free numeral as the argument `pool_k` (the task lets you change only that numeral). A claim PR proves `Pool.Task.Construction <numeral>`. -/
def _root_.Pool.Task.Construction (pool_k : Nat) : Prop :=
  ∃ S : Finset (Fin 24 → Fin 2), MinDist10 S ∧ pool_k ≤ S.card

end

section

/-- The official claim `submission_upper` with its free numeral as the argument `pool_k` (the task lets you change only that numeral). A claim PR proves `Pool.Task.Upper <numeral>`. -/
def _root_.Pool.Task.Upper (pool_k : Nat) : Prop :=
  ∀ S : Finset (Fin 24 → Fin 2), MinDist10 S → S.card ≤ pool_k

end


-- ===== pool module Pool.P0001.Code =====
section

/-!
# A (24, 144, 10) binary code

The 144 codewords are the code `A_24_10_144.txt` of Z. Chen, L. Zhu, F. Long, *Orbit unions and exchange walks:
seven new lower bounds for binary codes*, Zenodo, doi:10.5281/zenodo.23599650 (2026-10-23, CC BY 4.0).
Each word is stored as a natural number whose bit `i` is coordinate `i`.
The minimum distance is checked by `native_decide` on a Boolean pair check over the concrete list.
-/

namespace Pool.P0001

/-- The word of length 24 whose coordinate `i` is bit `i` of `n`. -/
def toWord (n : Nat) : Fin 24 → Fin 2 := fun i => if n.testBit i.val then 1 else 0

/-- The 144 codewords, encoded as 24-bit numbers. -/
def codeNums : List Nat := [
  10010401, 11464405, 5731747, 6366295, 8211977, 4923389, 11699339, 8705407,
  3202752, 429876, 16716866, 13190582, 13971432, 14908956, 1762666, 2929822,
  12338657, 9049109, 7573347, 4578967, 5878985, 7333181, 9862731, 10497983,
  272001, 3307381, 13364227, 16629239, 14800809, 14124637, 3022123, 1592543,
  1119152, 2572868, 14604594, 15239366, 16048792, 12759916, 3876890, 883182,
  7721073, 4424069, 12196595, 9194247, 9445721, 10907821, 6286299, 6928943,
  11970656, 8452500, 7955170, 5190422, 5462344, 6621372, 10261450, 11190846,
  2718897, 2043205, 15119923, 13690823, 13405593, 16440429, 214811, 3479279,
  906496, 3900660, 12722050, 16010870, 15213608, 14579164, 2617002, 1163102,
  16459665, 13465189, 3468563, 179431, 2021049, 2656077, 13704251, 15158735,
  9915536, 10558820, 5801490, 7264230, 7519672, 4516940, 12416826, 9119438,
  10220112, 11379620, 5519570, 6449446, 8258424, 4739724, 11651578, 8886286,
  14861648, 13931684, 2953170, 1793574, 472184, 3237260, 13172474, 16690958,
  10586641, 9952229, 7225491, 5771623, 4487993, 7482061, 9155003, 12443727,
  4827504, 8386692, 8807410, 11547142, 11294808, 10095020, 6525658, 5620526,
  5151297, 7916469, 8474819, 11993399, 11234153, 10304157, 6595051, 5435423,
  2765248, 1859636, 15072066, 13871798, 13615336, 16355612, 2666, 3562398,
  13779489, 14947285, 1935523, 2873687, 3650313, 123645, 16284043, 13510783]

/-- The codewords as words `Fin 24 → Fin 2`. -/
def codeList : List (Fin 24 → Fin 2) := codeNums.map toWord

/-- The code as a finset. -/
def code : Finset (Fin 24 → Fin 2) := codeList.toFinset

/-- Boolean check: any two entries of the list are equal or at distance at least 10. -/
def pairCheck : Bool :=
  codeList.all fun x => codeList.all fun y => decide (x = y) || decide (10 ≤ hammingDist x y)

theorem pairCheck_eq_true : pairCheck = true := by native_decide

theorem codeList_nodup : codeList.Nodup := by native_decide

theorem code_minDist10 : MinDist10 code := by
  intro x hx y hy hxy
  have hx' : x ∈ codeList := List.mem_toFinset.mp hx
  have hy' : y ∈ codeList := List.mem_toFinset.mp hy
  have h := pairCheck_eq_true
  simp only [pairCheck, List.all_eq_true] at h
  have h2 := h x hx' y hy'
  simpa [hxy] using h2

theorem code_card : code.card = 144 := by
  rw [code, List.toFinset_card_of_nodup codeList_nodup, codeList, List.length_map]
  rfl

theorem construction_144_proof : Pool.Task.Construction 144 :=
  ⟨code, code_minDist10, code_card.ge⟩

end Pool.P0001
end

-- ===== pool module Pool.P0001.Statement =====
section

/-!
# Main statement: `A(24,10) ≥ 144`

There is a binary code of length 24, minimum distance 10 and 144 codewords
(the code of Chen–Zhu–Long 2026, see `Pool.P0001.Code`).
-/

namespace Pool.P0001

theorem construction_144 : Pool.Task.Construction 144 := construction_144_proof

end Pool.P0001
end

-- ===== pool module Pool.P0042.Plotkin =====
section

namespace Pool.P0042

def Good (n : ℕ) (S : Finset (Fin n → Fin 2)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 10 ≤ hammingDist x y

/-- delete the last coordinate -/
def del {n : ℕ} (x : Fin (n+1) → Fin 2) : Fin n → Fin 2 := fun i => x (Fin.castSucc i)

theorem dist_del {n : ℕ} (x y : Fin (n+1) → Fin 2) (h : x (Fin.last n) = y (Fin.last n)) :
    hammingDist (del x) (del y) = hammingDist x y := by
  unfold hammingDist
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [del, h, ne_eq, not_true_eq_false, if_false, add_zero]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all

theorem shorten {n : ℕ} (B : ℕ) (hB : ∀ T : Finset (Fin n → Fin 2), Good n T → T.card ≤ B)
    (S : Finset (Fin (n+1) → Fin 2)) (hS : Good (n+1) S) : S.card ≤ 2 * B := by
  have key : ∀ b : Fin 2, (S.filter fun x => x (Fin.last n) = b).card ≤ B := by
    intro b
    set S' := S.filter fun x => x (Fin.last n) = b
    have hinj : Set.InjOn del (S' : Set (Fin (n+1) → Fin 2)) := by
      intro x hx y hy hxy
      by_contra hne
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      have h1 := hS x hx'.1 y hy'.1 hne
      rw [← dist_del x y (hx'.2.trans hy'.2.symm), hxy, hammingDist_self] at h1
      omega
    have hg : Good n (S'.image del) := by
      intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
      have ha' := Finset.mem_filter.mp ha; have hc' := Finset.mem_filter.mp hc
      have hac : a ≠ c := by rintro rfl; exact huv rfl
      rw [dist_del a c (ha'.2.trans hc'.2.symm)]
      exact hS a ha'.1 c hc'.1 hac
    have := hB _ hg
    rwa [Finset.card_image_of_injOn hinj] at this
  have hsplit : S.card = (S.filter fun x => x (Fin.last n) = 0).card
      + (S.filter fun x => x (Fin.last n) = 1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx; have : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        rcases this (x (Fin.last n)) with h | h <;> simp [hx, h]
      · rintro (h | h) <;> exact h.1
    · exact Finset.disjoint_filter.mpr fun x _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
  have := key 0; have := key 1; omega

theorem coord_count {n : ℕ} (T : Finset (Fin n → Fin 2)) (i : Fin n) :
    2 * (∑ x ∈ T, ∑ y ∈ T, (if x i ≠ y i then 1 else 0)) ≤ T.card ^ 2 := by
  set a := (T.filter fun y => y i = 0).card with ha
  set b := (T.filter fun y => y i = 1).card with hb
  have h01 : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
  have hab : a + b = T.card := by
    rw [ha, hb, ← Finset.card_union_of_disjoint]
    · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hy; rcases h01 (y i) with h | h <;> simp [hy, h]
    · exact Finset.disjoint_filter.mpr fun y _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
  have hin : ∀ x ∈ T, (∑ y ∈ T, (if x i ≠ y i then 1 else 0)) = if x i = 0 then b else a := by
    intro x _
    rw [Finset.sum_boole]
    rcases h01 (x i) with h | h
    · rw [if_pos h, hb]; apply congrArg Finset.card; ext y; simp only [Finset.mem_filter, h]
      constructor
      · rintro ⟨hy, hne⟩; refine ⟨hy, ?_⟩; rcases h01 (y i) with h' | h' <;> simp_all
      · rintro ⟨hy, h'⟩; exact ⟨hy, by rw [h']; decide⟩
    · rw [if_neg (by rw [h]; decide), ha]; apply congrArg Finset.card; ext y; simp only [Finset.mem_filter, h]
      constructor
      · rintro ⟨hy, hne⟩; refine ⟨hy, ?_⟩; rcases h01 (y i) with h' | h' <;> simp_all
      · rintro ⟨hy, h'⟩; exact ⟨hy, by rw [h']; decide⟩
  rw [Finset.sum_congr rfl hin, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have e1 : (T.filter fun x => x i = 0).card = a := rfl
  have e2 : (T.filter fun x => ¬ x i = 0).card = b := by
    rw [hb]; congr 1; ext y; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, h⟩; exact ⟨hy, by rcases h01 (y i) with h' | h' <;> simp_all⟩
    · rintro ⟨hy, h⟩; exact ⟨hy, by rw [h]; decide⟩
  rw [e1, e2, ← hab]
  nlinarith [sq_nonneg ((a:ℤ) - b)]

theorem plotkin19 (T : Finset (Fin 19 → Fin 2)) (h : Good 19 T) : T.card ≤ 20 := by
  set M := T.card
  -- lower bound on the distance sum
  have hlow : 10 * (M * (M - 1)) ≤ ∑ x ∈ T, ∑ y ∈ T, hammingDist x y := by
    have : ∀ x ∈ T, 10 * (M - 1) ≤ ∑ y ∈ T, hammingDist x y := by
      intro x hx
      rw [← Finset.add_sum_erase T _ hx, hammingDist_self, zero_add]
      have hc : (T.erase x).card = M - 1 := Finset.card_erase_of_mem hx
      have := Finset.card_nsmul_le_sum (T.erase x) (fun y => hammingDist x y) 10
        (fun y hy => h x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm)
      rw [hc, smul_eq_mul] at this; linarith
    calc 10 * (M * (M - 1)) = ∑ x ∈ T, 10 * (M - 1) := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum this
  -- upper bound via coordinates
  have hdist : ∀ x y : Fin 19 → Fin 2, hammingDist x y = ∑ i : Fin 19, (if x i ≠ y i then 1 else 0) := by
    intro x y; unfold hammingDist; rw [Finset.card_filter]
  have hup : 2 * (∑ x ∈ T, ∑ y ∈ T, hammingDist x y) ≤ 19 * M ^ 2 := by
    simp_rw [hdist]
    have hsw : (∑ x ∈ T, ∑ y ∈ T, ∑ i : Fin 19, (if x i ≠ y i then 1 else 0))
        = ∑ i : Fin 19, ∑ x ∈ T, ∑ y ∈ T, (if x i ≠ y i then 1 else 0) := by
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
      exact Finset.sum_comm
    rw [hsw, Finset.mul_sum]
    calc ∑ i : Fin 19, 2 * ∑ x ∈ T, ∑ y ∈ T, (if x i ≠ y i then 1 else 0)
        ≤ ∑ _i : Fin 19, M ^ 2 := Finset.sum_le_sum fun i _ => coord_count T i
      _ = 19 * M ^ 2 := by simp
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel] at hlow
  rw [hk] at hup hc
  nlinarith

end Pool.P0042
end

-- ===== pool module Pool.P0042.Statement =====
section

namespace Pool.P0042

/-- Every binary code of length 24 with minimum distance 10 has at most 640 words: shortening five times
(A(n+1,10) ≤ 2·A(n,10)) down to length 19, where the Plotkin bound gives A(19,10) ≤ 20. -/
theorem upper_640 : Pool.Task.Upper 640 := by
  have h20 : ∀ T : Finset (Fin 20 → Fin 2), Good 20 T → T.card ≤ 2 * 20 := shorten 20 plotkin19
  have h21 : ∀ T : Finset (Fin 21 → Fin 2), Good 21 T → T.card ≤ 2 * (2 * 20) := shorten _ h20
  have h22 : ∀ T : Finset (Fin 22 → Fin 2), Good 22 T → T.card ≤ 2 * (2 * (2 * 20)) := shorten _ h21
  have h23 : ∀ T : Finset (Fin 23 → Fin 2), Good 23 T → T.card ≤ 2 * (2 * (2 * (2 * 20))) := shorten _ h22
  have h24 : ∀ T : Finset (Fin 24 → Fin 2), Good 24 T → T.card ≤ 2 * (2 * (2 * (2 * (2 * 20)))) := shorten _ h23
  intro S hS
  exact h24 S hS

end Pool.P0042
end


/- Your work goes below. Prove at least one of the two claims.

Rules (machine-checked):
- You may change only the numeral in each claim statement; every other
  token of the claim lines must remain exactly as written, and each claim
  body must stay between its `-- CLAIM ... BEGIN/END` markers.
- No `sorry` / `admit` outside the claim bodies (a claim whose body still
  contains one simply does not score), no `axiom` / `sorryAx`, and no
  redefinition tricks: `notation`, `macro`, `syntax`, `elab`, `opaque`,
  `unsafe`, `extern`, `implemented_by`, `initialize` and the option
  `skipKernelTC` are forbidden everywhere in the file. The fixed part
  above must stay verbatim, and the claims must stay at the top level of
  the file (not inside a `namespace`).
- `native_decide` is allowed: the judge's axiom whitelist is `propext`,
  `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and
  `Lean.trustCompiler`.
- Auxiliary definitions and lemmas between the fixed part and the claims
  (or after them) are free. -/

/-- Construction claim: there exists a binary code of length 24 and
minimum distance 10 on at least `m` words, certifying `A(24,10) ≥ m`.
`m = 136` ties the published record construction (Laaksonen–Östergård
2016); `m ≥ 137` is a literature-level new result. Pick your `m`. -/
theorem submission_construction :
    ∃ S : Finset (Fin 24 → Fin 2), MinDist10 S ∧ 144 ≤ S.card :=
-- CLAIM submission_construction BEGIN
  by
    exact Pool.P0001.construction_144
-- CLAIM submission_construction END

/-- Upper-bound claim: every binary code of length 24 and minimum
distance 10 has at most `k` words, certifying `A(24,10) ≤ k`. `k = 268`
reproduces the published upper bound (Gijswijt–Mittelmann–Schrijver 2012,
semidefinite programming); `k ≤ 267` is a literature-level new result.
There is currently no mass-production route for this direction — the
published bound is a semidefinite-programming computation, not a
verifiable certificate scheme. The placeholder `1295` is the trivial
sphere-packing (Hamming) bound. Pick your `k`. -/
theorem submission_upper :
    ∀ S : Finset (Fin 24 → Fin 2), MinDist10 S → S.card ≤ 640 :=
-- CLAIM submission_upper BEGIN
  by
    exact Pool.P0042.upper_640
-- CLAIM submission_upper END
