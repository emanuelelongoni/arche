import Arche.Lessons.Linear.PivotPositions

/-! A reduced matrix is read off its row space: the space shows the pivot columns, and each nonzero
row is the only vector of the space with prescribed entries in them. Rows are numbered from zero, so
the first `r` rows are the rows `i` with `i < r`. -/

set_option autoImplicit false

namespace Arche.Lessons.Linear.UniqueByPivots

open Arche.Pivots (Leads Reduced)
open Arche.Lessons.Linear.PivotPositions (rowSpace pivots later occurs firstPositions)

variable {K : Type*} [Field K] {m n r : ℕ} {R S : Matrix (Fin m) (Fin n) K}

/-- The pivots of `R` stand in the columns `p 0 < p 1 < ⋯`, one in each of the first `r` rows
in this order, and all later rows are zero. -/
structure PivotList (R : Matrix (Fin m) (Fin n) K) (h : r ≤ m) (p : Fin r → Fin n) : Prop where
  increasing : StrictMono p
  leads : ∀ i : Fin r, Leads R (Fin.castLE h i) (p i)
  rest : ∀ i : Fin m, r ≤ i → ∀ j, R i j = 0

/-- Zero rows come last: a row above a nonzero row is nonzero. -/
lemma zerosLast {i k : Fin m} {j : Fin n} (hk : Leads R k j) (hik : i < k) :
    ¬ ∀ b, R i b = 0 := by
  obtain ⟨b, -, hb⟩ := hk.2.2 i hik
  exact fun zero => hb (zero b)

/-- In a reduced matrix the pivots belong to the first `r` rows, in increasing columns. -/
lemma exists_pivotList (hR : Reduced R) :
    ∃ (r : ℕ) (h : r ≤ m) (p : Fin r → Fin n), PivotList R h p := by
  classical
  -- `r` is the number of the first zero row, or `m` if there is none.
  have stop : ∃ r : ℕ, ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j, R i j = 0 :=
    ⟨m, fun i hi => absurd i.2 hi.not_gt⟩
  have bound : Nat.find stop ≤ m := Nat.find_min' stop fun i hi => absurd i.2 hi.not_gt
  have lead (i : Fin (Nat.find stop)) : ∃ j, Leads R (Fin.castLE bound i) j := by
    refine (hR _).resolve_left fun zero => Nat.find_min stop i.2 fun k hk => ?_
    refine (hR k).resolve_right ?_
    rintro ⟨j, hj⟩
    rcases hk.eq_or_lt with eq | lt
    · have same : Fin.castLE bound i = k := Fin.ext eq
      exact (occurs hj).2.1 (same ▸ zero j)
    · exact zerosLast hj (i := Fin.castLE bound i) lt zero
  choose p hp using lead
  exact ⟨_, bound, p, fun i k hik => later (hp i) (hp k) hik, hp, Nat.find_spec stop⟩

/-- The columns of the list are all the pivot columns. -/
lemma range_eq {h : r ≤ m} {p : Fin r → Fin n} (L : PivotList R h p) :
    Set.range p = pivots R := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, L.leads i⟩
  · rintro ⟨i, hi⟩
    have small : (i : ℕ) < r := by
      by_contra big
      exact (occurs hi).2.1 (L.rest i (not_lt.mp big) j)
    refine ⟨⟨i, small⟩, ?_⟩
    have hi' : Leads R i (p ⟨i, small⟩) := L.leads ⟨i, small⟩
    exact le_antisymm
      (le_of_not_gt fun lt => (occurs hi).2.1 (hi'.2.1 j lt))
      (le_of_not_gt fun lt => (occurs hi').2.1 (hi.2.1 _ lt))

/-- Step 1. Two reduced matrices with the same row space have the same pivot columns
`p 0 < p 1 < ⋯`, and in both the `i`-th row has its pivot in column `p i` for `i < r`. -/
lemma pivotsAgree (hR : Reduced R) (hS : Reduced S) (same : rowSpace S = rowSpace R) :
    ∃ (r : ℕ) (h : r ≤ m) (p : Fin r → Fin n), PivotList R h p ∧ PivotList S h p := by
  obtain ⟨r, h, p, L⟩ := exists_pivotList hR
  obtain ⟨s, h', q, M⟩ := exists_pivotList hS
  have ranges : Set.range q = Set.range p := by
    rw [range_eq L, range_eq M]
    exact (firstPositions R hR).2.2 m S hS same
  have sizes : s = r := by
    have := congrArg Set.ncard ranges
    simpa [← Set.image_univ, Set.ncard_image_of_injective, M.increasing.injective,
      L.increasing.injective, Set.ncard_univ] using this
  subst sizes
  have order : q = p := (M.increasing.range_inj_of_wellFoundedLT L.increasing).mp ranges
  subst order
  exact ⟨s, h, q, L, M⟩

/-- The entry of a pivot row in a pivot column: `1` in its own and `0` in the others. -/
lemma entry {h : r ≤ m} {p : Fin r → Fin n} (L : PivotList R h p) (i k : Fin r) :
    R (Fin.castLE h i) (p k) = if i = k then 1 else 0 := by
  rw [(L.leads k).1]
  simp only [(Fin.castLE_injective h).eq_iff]

/-- Step 2. If `v = c₁R₁ + ⋯ + cᵣRᵣ`, then the entry of `v` in column `p k` is `c k`. -/
lemma coefficient {h : r ≤ m} {p : Fin r → Fin n} (L : PivotList R h p)
    {v : Fin n → K} {c : Fin r → K} (sum : ∀ b, v b = ∑ i, c i * R (Fin.castLE h i) b)
    (k : Fin r) : v (p k) = c k := by
  rw [sum]
  simp [entry L]

/-- A vector of the row space is a combination of the first `r` rows, since the others are zero. -/
lemma firstRows {h : r ≤ m} {p : Fin r → Fin n} (L : PivotList R h p)
    {v : Fin n → K} (hv : v ∈ rowSpace R) :
    ∃ c : Fin r → K, ∀ b, v b = ∑ i, c i * R (Fin.castLE h i) b := by
  obtain ⟨c, sum⟩ := hv
  refine ⟨fun i => c (Fin.castLE h i), fun b => ?_⟩
  rw [sum]
  symm
  refine Finset.sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn (by simp) ?_
    fun _ _ => rfl
  intro i _ outside
  rw [L.rest i ?_ b, mul_zero]
  by_contra small
  exact outside ⟨⟨i, not_le.mp small⟩, by simp, rfl⟩

/-- Step 3. The nonzero rows agree. -/
lemma rowsAgree {h : r ≤ m} {p : Fin r → Fin n} (L : PivotList R h p) (M : PivotList S h p)
    (same : rowSpace S = rowSpace R) (i : Fin r) :
    S (Fin.castLE h i) = R (Fin.castLE h i) := by
  have inside : S (Fin.castLE h i) ∈ rowSpace R := same ▸ (occurs (M.leads i)).1
  obtain ⟨c, sum⟩ := firstRows L inside
  have value (k : Fin r) : c k = if i = k then 1 else 0 := by
    rw [← coefficient L sum k, entry M]
  funext b
  rw [sum]
  simp [value]

/-- Step 4. Two reduced matrices of one shape with the same row space are equal. -/
lemma equal_of_rowSpace (hR : Reduced R) (hS : Reduced S) (same : rowSpace S = rowSpace R) :
    R = S := by
  obtain ⟨r, h, p, L, M⟩ := pivotsAgree hR hS same
  funext i
  by_cases hi : (i : ℕ) < r
  · exact (rowsAgree L M same ⟨i, hi⟩).symm
  · funext j
    rw [L.rest i (not_lt.mp hi), M.rest i (not_lt.mp hi)]

/-- The rows of `P * R` are combinations of the rows of `R`, and so are their combinations. -/
lemma rowSpace_mul_subset (P : Matrix (Fin m) (Fin m) K) (R : Matrix (Fin m) (Fin n) K) :
    rowSpace (P * R) ⊆ rowSpace R := by
  rintro v ⟨c, sum⟩
  refine ⟨fun k => ∑ i, c i * P i k, fun b => ?_⟩
  rw [sum]
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The two forms of the hypothesis agree: the row spaces are equal exactly when there are
multipliers in both directions. -/
theorem rowSpace_eq_iff : rowSpace S = rowSpace R ↔
    (∃ P : Matrix (Fin m) (Fin m) K, P * R = S) ∧
      ∃ Q : Matrix (Fin m) (Fin m) K, Q * S = R := by
  have multiplier {A B : Matrix (Fin m) (Fin n) K} (sub : rowSpace B ⊆ rowSpace A) :
      ∃ P : Matrix (Fin m) (Fin m) K, P * A = B := by
    have row (i : Fin m) : B i ∈ rowSpace A := sub ⟨fun a => if a = i then 1 else 0, by simp⟩
    choose P hP using row
    exact ⟨Matrix.of P, Matrix.ext fun i j => by simp [Matrix.mul_apply, hP]⟩
  constructor
  · intro same
    exact ⟨multiplier same.subset, multiplier same.superset⟩
  · rintro ⟨⟨P, hP⟩, Q, hQ⟩
    exact Set.Subset.antisymm (hP ▸ rowSpace_mul_subset P R)
      (by simpa only [hQ] using rowSpace_mul_subset Q S)

/-- Certifies `lin.pivot.unique.proof-by-pivot-columns`: two reduced matrices of the same shape with
the same row space are equal, whether the row spaces are compared as sets of vectors or by two left
multipliers. -/
theorem unique (R S : Matrix (Fin m) (Fin n) K) (hR : Reduced R) (hS : Reduced S) :
    (rowSpace S = rowSpace R → R = S) ∧
    ((∃ P : Matrix (Fin m) (Fin m) K, P * R = S) →
      (∃ Q : Matrix (Fin m) (Fin m) K, Q * S = R) → R = S) :=
  ⟨equal_of_rowSpace hR hS,
    fun toS toR => equal_of_rowSpace hR hS (rowSpace_eq_iff.mpr ⟨toS, toR⟩)⟩

end Arche.Lessons.Linear.UniqueByPivots
