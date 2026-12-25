import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic
import Arche.Lessons.Tilings.Counts

set_option autoImplicit false

namespace Arche.Drills.Items.AllSignsPlus

/-!
Certificates for the drills of `library/drills/dev.lin.det.permanent.all-signs-plus.yaml`.

`A.permanent` is Mathlib's permanent, the sum of the products `∏ j, A (σ j) j` over all permutations `σ`.
Rows, columns, guests and presents are counted from `0`.

A square of a board is a pair `(x, y)` of integers, where `x` counts the columns and `y` the rows. Two
squares are neighbours (`Adj`) if they have a common side, and a domino is a set of two neighbours. A tiling
of a set `R` of squares (`IsTiling R T`) is a set `T` of dominoes inside `R` such that each square of `R`
lies in exactly one of them, and `count R` is the number of the tilings of `R`. These definitions are in
`Arche/Lessons/Tilings/Shared.lean` and `Arche/Lessons/Tilings/Counts.lean`.
-/

open Matrix Equiv
open Arche.Lessons.Tilings.Shared Arche.Lessons.Tilings.Counts

/-! ### Counting pairings -/

/-- Drill `dev.lin.det.permanent.all-signs-plus/three-permanents`. The three permanents are `7`, `3` and
`24`. The other parts are the question and the explanation: for matrices of every size over every
commutative ring, the determinant is the sum of the products with the signs of the permutations, and the
permanent is the sum of the same products without them; the first sum is `2 · 3 + 1 · 1`; in the second
matrix the products that are not `0` are those of the identity, of the exchange of the first two columns and
of the exchange of the first and the third, and each of them is `1`; there are `4! = 24` permutations of four
things, and for each of them the product in the third matrix is `1`. -/
theorem three_permanents :
    ((!![2, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℤ).permanent = 7 ∧
      (!![1, 1, 1; 1, 1, 0; 1, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ).permanent = 3 ∧
      (of fun _ _ => 1 : Matrix (Fin 4) (Fin 4) ℤ).permanent = 24) ∧
    (∀ {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R),
      A.det = ∑ σ : Perm n, ((Perm.sign σ : ℤ) : R) * ∏ j, A (σ j) j ∧
      A.permanent = ∑ σ : Perm n, ∏ j, A (σ j) j) ∧
    (!![2, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℤ).permanent = 2 * 3 + 1 * 1 ∧
    (∀ σ : Perm (Fin 3),
      (∏ j, (!![1, 1, 1; 1, 1, 0; 1, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) (σ j) j ≠ 0 ↔
        σ = 1 ∨ σ = swap 0 1 ∨ σ = swap 0 2) ∧
      (∏ j, (!![1, 1, 1; 1, 1, 0; 1, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) (σ j) j ≠ 0 →
        ∏ j, (!![1, 1, 1; 1, 1, 0; 1, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) (σ j) j = 1)) ∧
    (Fintype.card (Perm (Fin 4)) = Nat.factorial 4 ∧ Nat.factorial 4 = 24) ∧
    ∀ σ : Perm (Fin 4), ∏ j, (of fun _ _ => 1 : Matrix (Fin 4) (Fin 4) ℤ) (σ j) j = 1 := by
  refine ⟨⟨by decide, by decide, ?_⟩, fun A => ⟨det_apply' A, rfl⟩, by decide, by decide,
    ⟨by simp [Fintype.card_perm], rfl⟩, by simp⟩
  simp [permanent, Fintype.card_perm, Nat.factorial]

/-- The ways to give the presents out again: `σ g` is the guest who had brought the present that `g` gets.
Each present goes to one guest, so `σ` is a permutation, and nobody gets the own present back. -/
def GivenOut (G : Type*) : Set (Perm G) := {σ | ∀ g, σ g ≠ g}

/-- The number of ways depends only on the number of the guests. -/
lemma card_givenOut (G : Type*) [Fintype G] :
    Nat.card (GivenOut G) = numDerangements (Fintype.card G) := by
  classical
  rw [← card_derangements_eq_numDerangements, ← Nat.card_eq_fintype_card]
  rfl

/-- Drill `dev.lin.det.permanent.all-signs-plus/own-present`. For any three guests there are `2` ways, and
for any four guests `9`. The other parts are the explanation, with the guests `0, 1, 2` and `0, 1, 2, 3`: of
three guests, guest `0` gets present `1` or `2`, and for each of the two there is one way; of four guests,
if guest `0` gets present `1`, there is one way for each present `0`, `2`, `3` that guest `1` can get, and in
the first of them `2` and `3` exchange; there are three ways for each present that guest `0` can get; and for
every finite set of guests the number of ways is the permanent of the table with `0` on the diagonal and `1`
elsewhere. -/
theorem own_present :
    (∀ (G : Type*) [Fintype G], Fintype.card G = 3 → Nat.card (GivenOut G) = 2) ∧
    (∀ (G : Type*) [Fintype G], Fintype.card G = 4 → Nat.card (GivenOut G) = 9) ∧
    (∀ k : Fin 3, k ≠ 0 → ∃! σ : Perm (Fin 3), σ ∈ GivenOut (Fin 3) ∧ σ 0 = k) ∧
    (∀ σ ∈ GivenOut (Fin 4), σ 0 = 1 → σ 1 = 0 → σ 2 = 3 ∧ σ 3 = 2) ∧
    (∀ k : Fin 4, k ≠ 1 → ∃! σ : Perm (Fin 4), σ ∈ GivenOut (Fin 4) ∧ σ 0 = 1 ∧ σ 1 = k) ∧
    (∀ k : Fin 4, k ≠ 0 → {σ ∈ GivenOut (Fin 4) | σ 0 = k}.ncard = 3) ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G],
      (of fun i j => if i = j then 0 else 1 : Matrix G G ℕ).permanent = Nat.card (GivenOut G) := by
  refine ⟨fun G _ h => ?_, fun G _ h => ?_, ?_, ?_, ?_, ?_, fun G _ _ => ?_⟩
  · rw [card_givenOut, h]; rfl
  · rw [card_givenOut, h]; rfl
  · simp only [GivenOut, Set.mem_ofPred_eq, ExistsUnique]
    decide
  · simp only [GivenOut, Set.mem_ofPred_eq]
    decide
  · simp only [GivenOut, Set.mem_ofPred_eq, ExistsUnique]
    decide
  · intro k hk
    have e : {σ ∈ GivenOut (Fin 4) | σ 0 = k} =
        ((Finset.univ.filter fun σ : Perm (Fin 4) => (∀ g, σ g ≠ g) ∧ σ 0 = k : Finset _) :
          Set (Perm (Fin 4))) := by
      ext σ; simp [GivenOut]
    rw [e, Set.ncard_coe_finset]
    clear e
    revert k
    decide
  · classical
    have (σ : Perm G) : ∏ j, (of fun i j => if i = j then 0 else 1 : Matrix G G ℕ) (σ j) j =
        if ∀ g, σ g ≠ g then 1 else 0 := by
      split_ifs with h
      · exact Finset.prod_eq_one fun j _ => by simp [h j]
      · push Not at h
        obtain ⟨g, hg⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ g) (by simp [hg])
    simp only [permanent, this, Finset.sum_boole, Nat.cast_id]
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.refl _)

/-! ### What survives without signs -/

/-- The permanent of the matrix with the columns `a` and `b`. -/
def per {R : Type*} [CommRing R] (a b : Fin 2 → R) : R := !![a 0, b 0; a 1, b 1].permanent

/-- The permanent of a matrix of size `2`. -/
lemma per_eq {R : Type*} [CommRing R] (a b : Fin 2 → R) : per a b = a 0 * b 1 + a 1 * b 0 := by
  have e : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
  rw [per, permanent, e, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]

/-- The permanent of a matrix of any size is additive in each column. -/
lemma permanent_updateCol_add {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R)
    (j : n) (u v : n → R) :
    (A.updateCol j (u + v)).permanent = (A.updateCol j u).permanent + (A.updateCol j v).permanent := by
  simp only [permanent, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h (w : n → R) : ∏ i, A.updateCol j w (σ i) i =
      w (σ j) * ∏ i ∈ Finset.univ.erase j, A (σ i) i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), updateCol_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => updateCol_ne (Finset.ne_of_mem_erase hi)
  rw [h, h, h, Pi.add_apply, add_mul]

/-- Drill `dev.lin.det.permanent.all-signs-plus/two-columns`. For all columns `a` and `b` of length `2` over
any commutative ring with `per(a, b) = 5` and `per(a, a) = 4`, the four values are `5`, `9`, `30` and `1`.
The other parts are the explanation: there are such columns of integers, `a = (1, 2)` and `b = (2, 1)`; and
for matrices of every size an exchange of two columns does not change the permanent, and the permanent is
linear in each column. -/
theorem two_columns :
    (∀ {R : Type*} [CommRing R] (a b : Fin 2 → R), per a b = 5 → per a a = 4 →
      per b a = 5 ∧ per a (a + b) = 9 ∧ per ((2 : R) • a) ((3 : R) • b) = 30 ∧ per a (b - a) = 1) ∧
    (per (![1, 2] : Fin 2 → ℤ) ![2, 1] = 5 ∧ per (![1, 2] : Fin 2 → ℤ) ![1, 2] = 4) ∧
    ∀ {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R),
      (∀ i j : n, (A.submatrix id (swap i j)).permanent = A.permanent) ∧
      ∀ (j : n) (u v : n → R) (c : R),
        (A.updateCol j (u + v)).permanent =
          (A.updateCol j u).permanent + (A.updateCol j v).permanent ∧
        (A.updateCol j (c • u)).permanent = c * (A.updateCol j u).permanent := by
  refine ⟨fun a b h h' => ?_, by simp [per_eq], fun A => ⟨fun i j => permanent_permute_rows _ A,
    fun j u v c => ⟨permanent_updateCol_add A j u v, permanent_updateCol_smul A j c u⟩⟩⟩
  simp only [per_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h
  · linear_combination h + h'
  · linear_combination 6 * h
  · linear_combination h - h'

/-- The determinant and the permanent of an integer matrix differ by an even number. -/
lemma two_dvd_sub {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    2 ∣ A.permanent - A.det := by
  rw [det_apply', permanent, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun σ _ => ?_
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp only [h] <;> push_cast <;> omega

/-- Drill `dev.lin.det.permanent.all-signs-plus/odd-determinant`. No: if a square matrix of integers of any
size has the determinant `7`, its permanent is not `0`. The other parts are the explanation: a sign does not
change whether an integer is even; the permanent of every square matrix of integers is even exactly if its
determinant is even; so with the determinant `7` the permanent is odd. There are such matrices of size `2`,
for example the one with the rows `(7, 0)` and `(0, 1)`. -/
theorem odd_determinant :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ), A.det = 7 → A.permanent ≠ 0) ∧
    (∀ k : ℤ, Even (-k) ↔ Even k) ∧
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ),
      (Even A.permanent ↔ Even A.det) ∧ (A.det = 7 → Odd A.permanent)) ∧
    (!![7, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 7 := by
  refine ⟨fun A h h' => ?_, fun k => even_neg, fun A => ⟨?_, fun h => ?_⟩, by simp [det_fin_two]⟩
  · have := two_dvd_sub A
    omega
  · have := two_dvd_sub A
    rw [Int.even_iff, Int.even_iff]
    omega
  · have := two_dvd_sub A
    rw [Int.odd_iff]
    omega

/-! ### Dominoes -/

/-- The board with `r` rows and `c` columns. -/
def board (r c : ℕ) : Finset Cell := Finset.Ico (0 : ℤ) c ×ˢ Finset.Ico (0 : ℤ) r

lemma mem_board {r c : ℕ} {x y : ℤ} :
    (x, y) ∈ board r c ↔ (0 ≤ x ∧ x < c) ∧ 0 ≤ y ∧ y < r := by
  simp [board]

/-- The upright domino in the column `x` of a board with two rows. -/
def uprightDomino (x : ℤ) : Finset Cell := {(x, 0), (x, 1)}

/-- The lying domino in the row `y` and the columns `x` and `x + 1`. -/
def lyingDomino (x y : ℤ) : Finset Cell := {(x + 1, y), (x, y)}

/-- The last column is covered by an upright domino or by two lying ones, and not in both ways. -/
lemma last_column {n : ℕ} {T : Finset (Finset Cell)} (h : IsTiling (board 2 (n + 2)) T) :
    (uprightDomino (n + 1) ∈ T ∧ lyingDomino n 0 ∉ T) ∨
      (uprightDomino (n + 1) ∉ T ∧ lyingDomino n 0 ∈ T ∧ lyingDomino n 1 ∈ T) := by
  have not_both : uprightDomino (n + 1) ∈ T → lyingDomino n 0 ∉ T := fun h1 h2 => by
    simpa using h.partner_unique h1 h2
  by_cases hu : uprightDomino (n + 1) ∈ T
  · exact Or.inl ⟨hu, not_both hu⟩
  refine Or.inr ⟨hu, ?_, ?_⟩
  · obtain ⟨⟨x, y⟩, hd⟩ := h.partner (c := ((n : ℤ) + 1, 0))
      (mem_board.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
    have hb := mem_board.1 (h.right_mem hd)
    have ha := h.adj hd
    unfold Adj RowAdj ColAdj at ha
    push_cast at hb
    dsimp only at ha hb
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (x = n + 1 ∧ y = 1) ∨ (x = n ∧ y = 0) := by omega
    · exact absurd hd hu
    · exact hd
  · obtain ⟨⟨x, y⟩, hd⟩ := h.partner (c := ((n : ℤ) + 1, 1))
      (mem_board.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
    have hb := mem_board.1 (h.right_mem hd)
    have ha := h.adj hd
    unfold Adj RowAdj ColAdj at ha
    push_cast at hb
    dsimp only at ha hb
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (x = n + 1 ∧ y = 0) ∨ (x = n ∧ y = 1) := by omega
    · exact absurd (by rwa [Finset.pair_comm] at hd) hu
    · exact hd

/-- The tilings with an upright domino in the last column are counted by one column less. -/
lemma count_upright (n : ℕ) :
    {T | IsTiling (board 2 (n + 2)) T ∧ uprightDomino (n + 1) ∈ T}.ncard = count (board 2 (n + 1)) := by
  rw [uprightDomino, count_with (mem_board.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
    (mem_board.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩) (by unfold Adj RowAdj ColAdj; omega)]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_sdiff, mem_board, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  push_cast
  omega

/-- The two lying dominoes tile the last two columns. -/
lemma tiling_lying (n : ℕ) : IsTiling (lyingDomino n 0 ∪ lyingDomino n 1)
    {lyingDomino n 0, lyingDomino n 1} := by
  have h0 : Adj ((n : ℤ) + 1, 0) (n, 0) := by unfold Adj RowAdj ColAdj; omega
  have h1 : Adj ((n : ℤ) + 1, 1) (n, 1) := by unfold Adj RowAdj ColAdj; omega
  rw [Finset.insert_eq]
  refine union (Q := lyingDomino n 0) Finset.subset_union_left (single h0) ?_
  rw [Finset.union_sdiff_cancel_left (by simp [lyingDomino])]
  exact single h1

/-- The tilings with two lying dominoes in the last two columns are counted by two columns less. -/
lemma count_lying (n : ℕ) :
    {T | IsTiling (board 2 (n + 2)) T ∧ lyingDomino n 0 ∈ T ∧ lyingDomino n 1 ∈ T}.ncard =
      count (board 2 n) := by
  have hQ : lyingDomino n 0 ∪ lyingDomino n 1 ⊆ board 2 (n + 2) := by
    rintro ⟨x, y⟩ h
    simp only [lyingDomino, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at h
    rw [mem_board]
    push_cast
    omega
  have h := count_containing hQ (tiling_lying n)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h
  rw [h]
  congr 1
  ext ⟨x, y⟩
  simp only [lyingDomino, Finset.mem_sdiff, mem_board, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  push_cast
  omega

/-- From three columns on, each number is the sum of the two before it. -/
lemma count_step (n : ℕ) :
    count (board 2 (n + 2)) = count (board 2 (n + 1)) + count (board 2 n) := by
  rw [← count_upright n, ← count_lying n, count, ← Set.ncard_union_eq ?_
    ((finite_tilings _).subset (Set.ofPred_subset_ofPred.2 fun T h => h.1))
    ((finite_tilings _).subset (Set.ofPred_subset_ofPred.2 fun T h => h.1))]
  · congr 1
    ext T
    refine ⟨fun hT => ?_, fun hT => hT.elim And.left And.left⟩
    exact (last_column hT).imp (fun h => ⟨hT, h.1⟩) fun h => ⟨hT, h.2⟩
  · rw [Set.disjoint_left]
    rintro T ⟨hT, h⟩ ⟨-, h', -⟩
    rcases last_column hT with k | k
    · exact k.2 h'
    · exact k.1 h

/-- The board without columns has one tiling, the empty one. -/
lemma count_zero : count (board 2 0) = 1 := by
  rw [show board 2 0 = ∅ by simp [board], count_empty]

/-- The board with one column has one tiling. -/
lemma count_one : count (board 2 1) = 1 := by
  rw [count_forced (0, 0) (0, 1) (by decide) (by decide) (by decide) (by decide),
    show board 2 1 \ {(0, 0), (0, 1)} = ∅ by decide, count_empty]

/-- Drill `dev.lin.det.permanent.all-signs-plus/two-rows-of-squares`. The board with two rows and four
columns has `5` tilings, and the one with six columns has `13`. The other parts are the explanation, for
every board with two rows and `n + 2` columns: in each tiling the last column is covered by an upright
domino, or by two lying ones that also cover the column before it, and not both; the tilings of the first
kind are as many as those of the board with one column less, the tilings of the second kind as many as those
of the board with two columns less; so each number is the sum of the two before it; and for
`1, 2, 3, 4, 5, 6` columns the numbers are `1, 2, 3, 5, 8, 13`. -/
theorem two_rows_of_squares :
    (count (board 2 4) = 5 ∧ count (board 2 6) = 13) ∧
    (∀ (n : ℕ) (T : Finset (Finset Cell)), IsTiling (board 2 (n + 2)) T →
      (uprightDomino (n + 1) ∈ T ∧ lyingDomino n 0 ∉ T) ∨
      (uprightDomino (n + 1) ∉ T ∧ lyingDomino n 0 ∈ T ∧ lyingDomino n 1 ∈ T)) ∧
    (∀ n : ℕ,
      {T | IsTiling (board 2 (n + 2)) T ∧ uprightDomino (n + 1) ∈ T}.ncard = count (board 2 (n + 1)) ∧
      {T | IsTiling (board 2 (n + 2)) T ∧ lyingDomino n 0 ∈ T ∧ lyingDomino n 1 ∈ T}.ncard =
        count (board 2 n) ∧
      count (board 2 (n + 2)) = count (board 2 (n + 1)) + count (board 2 n)) ∧
    (count (board 2 1) = 1 ∧ count (board 2 2) = 2 ∧ count (board 2 3) = 3 ∧
      count (board 2 4) = 5 ∧ count (board 2 5) = 8 ∧ count (board 2 6) = 13) := by
  have h2 := count_step 0
  have h3 := count_step 1
  have h4 := count_step 2
  have h5 := count_step 3
  have h6 := count_step 4
  norm_num [count_zero, count_one] at h2 h3 h4 h5 h6
  rw [h2] at h3 h4
  norm_num at h3
  rw [h3] at h4 h5
  norm_num at h4
  rw [h4] at h5 h6
  norm_num at h5
  rw [h5] at h6
  exact ⟨⟨h4, h6⟩, fun n T h => last_column h,
    fun n => ⟨count_upright n, count_lying n, count_step n⟩, count_one, h2, h3, h4, h5, h6⟩

/-- Let every domino of a tiling contain exactly one square with the property `p`. Then there are as many
squares with this property as dominoes. -/
lemma card_filter_eq {R : Finset Cell} {T : Finset (Finset Cell)} (h : IsTiling R T) (p : Cell → Prop)
    [DecidablePred p] (hp : ∀ d ∈ T, (d.filter p).card = 1) : (R.filter p).card = T.card := by
  have e : R.filter p = T.biUnion fun d => d.filter p := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hc, pc⟩
      obtain ⟨d, ⟨hd, cd⟩, -⟩ := h.cover c hc
      exact ⟨d, hd, cd, pc⟩
    · rintro ⟨d, hd, cd, pc⟩
      exact ⟨h.inside d hd cd, pc⟩
  rw [e, Finset.card_biUnion, Finset.sum_congr rfl hp, Finset.sum_const, smul_eq_mul, mul_one]
  intro d hd d' hd' ne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro c hc hc'
  exact ne (h.eq_of_mem hd hd' (Finset.mem_filter.1 hc).1 (Finset.mem_filter.1 hc').1)

/-- A domino covers one black square and one white one. -/
lemma domino_colours {d : Finset Cell} (h : IsDomino d) :
    (d.filter Black).card = 1 ∧ (d.filter fun c => ¬ Black c).card = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := h
  have := hab.black
  by_cases hb : Black b
  · have ha : ¬ Black a := fun h => this.1 h hb
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb]
  · have ha : Black a := this.2 hb
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb]

/-- The dominoes of a tiling cover as many black squares as there are dominoes, and as many white ones. -/
lemma tiling_colours {R : Finset Cell} {T : Finset (Finset Cell)} (h : IsTiling R T) :
    (R.filter Black).card = T.card ∧ (R.filter fun c => ¬ Black c).card = T.card :=
  ⟨card_filter_eq h _ fun d hd => (domino_colours (h.domino d hd)).1,
    card_filter_eq h _ fun d hd => (domino_colours (h.domino d hd)).2⟩

/-- Drill `dev.lin.det.permanent.all-signs-plus/two-corners-missing`. No: the board of `6` by `6` squares
has no tiling if two opposite corners are cut out, whichever pair it is. The other parts are the
explanation: `34` squares are left; a square is black if the sum of its coordinates is even, so neighbours
have different colours; the two corners of each pair have the same colour; `18` squares of one colour are
left and `16` of the other; a domino covers one square of each colour; and in every tiling of any set of
squares, the number of black squares and the number of white squares are both the number of the dominoes. -/
theorem two_corners_missing :
    ((¬ ∃ T, IsTiling (board 6 6 \ {(0, 0), (5, 5)}) T) ∧
      ¬ ∃ T, IsTiling (board 6 6 \ {(0, 5), (5, 0)}) T) ∧
    ((board 6 6 \ {(0, 0), (5, 5)}).card = 34 ∧ (board 6 6 \ {(0, 5), (5, 0)}).card = 34) ∧
    (∀ a b : Cell, Adj a b → (Black a ↔ ¬ Black b)) ∧
    ((Black (0, 0) ∧ Black (5, 5)) ∧ ¬ Black (0, 5) ∧ ¬ Black (5, 0)) ∧
    (((board 6 6 \ {(0, 0), (5, 5)}).filter Black).card = 16 ∧
      ((board 6 6 \ {(0, 0), (5, 5)}).filter fun c => ¬ Black c).card = 18 ∧
      ((board 6 6 \ {(0, 5), (5, 0)}).filter Black).card = 18 ∧
      ((board 6 6 \ {(0, 5), (5, 0)}).filter fun c => ¬ Black c).card = 16) ∧
    (∀ d, IsDomino d → (d.filter Black).card = 1 ∧ (d.filter fun c => ¬ Black c).card = 1) ∧
    ∀ (R : Finset Cell) (T : Finset (Finset Cell)), IsTiling R T →
      (R.filter Black).card = T.card ∧ (R.filter fun c => ¬ Black c).card = T.card := by
  have c1 : ((board 6 6 \ {(0, 0), (5, 5)}).filter Black).card = 16 := by decide
  have c2 : ((board 6 6 \ {(0, 0), (5, 5)}).filter fun c => ¬ Black c).card = 18 := by decide
  have c3 : ((board 6 6 \ {(0, 5), (5, 0)}).filter Black).card = 18 := by decide
  have c4 : ((board 6 6 \ {(0, 5), (5, 0)}).filter fun c => ¬ Black c).card = 16 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨by decide, by decide⟩, fun a b h => h.black, by decide, ⟨c1, c2, c3, c4⟩,
    fun d h => domino_colours h, fun R T h => tiling_colours h⟩
  · rintro ⟨T, h⟩
    have := tiling_colours h
    omega
  · rintro ⟨T, h⟩
    have := tiling_colours h
    omega

end Arche.Drills.Items.AllSignsPlus
