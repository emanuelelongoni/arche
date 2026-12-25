import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ThousandRows

/-!
Certificates for the drills of `library/drills/dev.lin.rank.rows.thousand-rows.yaml`.

`A.row i` and `A.col j` are the rows and the columns of a matrix `A`, and `A.rank` is the dimension of
the span of its columns. Rows and columns are counted from `0`, so the row `i` of a drill is the row
`i - 1` here.
-/

open Module Matrix Submodule

universe u v w

section General
variable {K : Type*} [Field K]

/-- A product through a matrix with `k` columns has rank at most `k`. -/
lemma rank_mul_le_width {m n k : ℕ} (B : Matrix (Fin m) (Fin k) K) (C : Matrix (Fin k) (Fin n) K) :
    (B * C).rank ≤ k :=
  (rank_mul_le_left B C).trans (rank_le_width B)

/-- Every matrix is a product whose width is its rank. -/
lemma exists_factorisation {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    ∃ (B : Matrix (Fin m) (Fin A.rank) K) (C : Matrix (Fin A.rank) (Fin n) K), A = B * C := by
  let b : Basis (Fin A.rank) K (span K (Set.range A.col)) :=
    finBasisOfFinrankEq _ _ (finrank_span_range_col A)
  let a (j : Fin n) : span K (Set.range A.col) := ⟨A.col j, subset_span ⟨j, rfl⟩⟩
  refine ⟨of fun i l => (b l : Fin m → K) i, of fun l j => b.repr (a j) l, ?_⟩
  ext i j
  have e := congrArg (fun x : span K (Set.range A.col) => (x : Fin m → K) i) (b.sum_repr (a j))
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul] at e
  simp only [Matrix.mul_apply, of_apply]
  simp only [mul_comm] at e ⊢
  exact e.symm

/-- If `k` columns are independent, then the rank is at least `k`. -/
lemma le_rank {m n k : ℕ} (A : Matrix (Fin m) (Fin n) K) (f : Fin k → Fin n)
    (h : LinearIndependent K (A.col ∘ f)) : k ≤ A.rank := by
  have h1 := finrank_span_eq_card h
  rw [Fintype.card_fin] at h1
  rw [← h1, ← finrank_span_range_col]
  exact finrank_mono (span_mono (Set.range_comp_subset_range _ _))

/-- Every size of matrices has a matrix of each rank that fits. -/
lemma exists_rank (K : Type*) [Field K] {m n r : ℕ} (hm : r ≤ m) (hn : r ≤ n) :
    ∃ A : Matrix (Fin m) (Fin n) K, A.rank = r := by
  let B : Matrix (Fin m) (Fin r) K := of fun i l => if i = Fin.castLE hm l then 1 else 0
  let C : Matrix (Fin r) (Fin n) K := of fun l j => if j = Fin.castLE hn l then 1 else 0
  refine ⟨B * C, le_antisymm (rank_mul_le_width B C) (le_rank _ (Fin.castLE hn) ?_)⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simpa [B, C, Matrix.mul_apply] using congrFun hg (Fin.castLE hm i)

/-- If a finite list of vectors spans a space of dimension at most `2`, then two places of the list
are enough to combine all of it. -/
lemma two_places {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} (a : Fin n → V) (hn : 0 < n)
    (h : finrank K (span K (Set.range a)) ≤ 2) : ∃ j j', ∀ l, a l ∈ span K {a j, a j'} := by
  have : Module.Finite K (span K (Set.range a)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range a)
  obtain ⟨f, hf, hs, -⟩ := exists_fun_fin_finrank_span_eq K (Set.range a)
  choose p hp using hf
  let g (t : ℕ) : Fin n := if ht : t < finrank K (span K (Set.range a)) then p ⟨t, ht⟩ else ⟨0, hn⟩
  refine ⟨g 0, g 1, fun l => ?_⟩
  have hl : a l ∈ span K (Set.range f) := by
    rw [hs]; exact subset_span ⟨l, rfl⟩
  refine span_le.2 ?_ hl
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have hg : a (g t) = f ⟨t, ht⟩ := by simp only [g, ht, dite_true, hp]
  rw [← hg]
  have ht2 : t < 2 := ht.trans_le h
  interval_cases t
  · exact subset_span (by simp)
  · exact subset_span (by simp)

/-- The span of two vectors has dimension at most `2`. -/
lemma finrank_le_two {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} (a : Fin n → V) (x y : V)
    (h : ∀ i, a i ∈ span K {x, y}) : finrank K (span K (Set.range a)) ≤ 2 := by
  classical
  have h1 : span K (Set.range a) ≤ span K (({x, y} : Finset V) : Set V) := by
    rw [span_le]; rintro _ ⟨i, rfl⟩; simpa using h i
  exact (finrank_mono h1).trans ((finrank_span_finset_le_card _).trans Finset.card_le_two)

end General

/-! ### How thin can it be? -/

/-- The table of rational numbers with ten rows and ten columns and the entry `f i j` in row `i` and
column `j`, where `i` and `j` go from `1` to `10`. -/
def table (f : ℚ → ℚ → ℚ) : Matrix (Fin 10) (Fin 10) ℚ :=
  of fun i j => f ((i : ℕ) + 1) ((j : ℕ) + 1)

/-- The table with the entries `2 ^ (i + j)`. -/
def powers : Matrix (Fin 10) (Fin 10) ℚ := of fun i j => 2 ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))

/-- Drill `dev.lin.rank.rows.thousand-rows/ranks-of-tables`. The three tables have the ranks `1`, `2`
and `3`. The other parts are the explanation: the entries are sums of one, two and three products of a
factor for the row and a factor for the column, and the first column, the first two columns and the
first three columns are independent. -/
theorem ranks_of_tables :
    (powers.rank = 1 ∧
      (table fun i j => i ^ 2 + j ^ 2).rank = 2 ∧
      (table fun i j => (i * j + 1) ^ 2).rank = 3) ∧
    ((∀ i j : ℕ, (2 : ℚ) ^ (i + j) = 2 ^ i * 2 ^ j) ∧
      (∀ i j : ℚ, i ^ 2 + j ^ 2 = i ^ 2 * 1 + 1 * j ^ 2) ∧
      (∀ i j : ℚ, (i * j + 1) ^ 2 = i ^ 2 * j ^ 2 + 2 * i * j + 1 * 1)) ∧
    LinearIndependent ℚ (powers.col ∘ ![0]) ∧
    LinearIndependent ℚ ((table fun i j => i ^ 2 + j ^ 2).col ∘ ![0, 1]) ∧
    LinearIndependent ℚ ((table fun i j => (i * j + 1) ^ 2).col ∘ ![0, 1, 2]) := by
  have l1 : LinearIndependent ℚ (powers.col ∘ ![0]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    simp [powers] at h0
    fin_cases i
    exact h0
  have l2 : LinearIndependent ℚ ((table fun i j => i ^ 2 + j ^ 2).col ∘ ![0, 1]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [table, Fin.sum_univ_two, Function.swap] at h0 h1
    norm_num at h0 h1
    rw [Fin.forall_fin_two]
    constructor <;> linarith
  have l3 : LinearIndependent ℚ ((table fun i j => (i * j + 1) ^ 2).col ∘ ![0, 1, 2]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [table, Fin.sum_univ_three, Function.swap] at h0 h1 h2
    norm_num at h0 h1 h2
    have a0 : g 0 = 0 := by linarith
    have a1 : g 1 = 0 := by linarith
    have a2 : g 2 = 0 := by linarith
    intro i
    fin_cases i
    exacts [a0, a1, a2]
  refine ⟨⟨le_antisymm ?_ (le_rank _ _ l1), le_antisymm ?_ (le_rank _ _ l2),
    le_antisymm ?_ (le_rank _ _ l3)⟩, ⟨fun i j => pow_add _ _ _, fun i j => by ring,
    fun i j => by ring⟩, l1, l2, l3⟩
  · have : powers = (of fun i _ => 2 ^ ((i : ℕ) + 1) : Matrix (Fin 10) (Fin 1) ℚ) *
        (of fun _ j => 2 ^ ((j : ℕ) + 1) : Matrix (Fin 1) (Fin 10) ℚ) := by
      ext i j
      simp only [powers, Matrix.mul_apply, of_apply, Fin.sum_univ_one, pow_add]
    rw [this]
    exact rank_mul_le_width _ _
  · have : (table fun i j => i ^ 2 + j ^ 2) =
        (of fun i => ![((i : ℕ) + 1 : ℚ) ^ 2, 1] : Matrix (Fin 10) (Fin 2) ℚ) *
        (of ![fun _ => 1, fun j => ((j : ℕ) + 1 : ℚ) ^ 2] : Matrix (Fin 2) (Fin 10) ℚ) := by
      ext i j
      simp [table, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]
    exact rank_mul_le_width _ _
  · have : (table fun i j => (i * j + 1) ^ 2) =
        (of fun i => ![((i : ℕ) + 1 : ℚ) ^ 2, 2 * ((i : ℕ) + 1 : ℚ), 1] :
          Matrix (Fin 10) (Fin 3) ℚ) *
        (of ![fun j => ((j : ℕ) + 1 : ℚ) ^ 2, fun j => ((j : ℕ) + 1 : ℚ), fun _ => 1] :
          Matrix (Fin 3) (Fin 10) ℚ) := by
      ext i j
      simp [table, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    rw [this]
    exact rank_mul_le_width _ _

/-- Drill `dev.lin.rank.rows.thousand-rows/numbers-to-store`. Let `A` be a matrix of rank `5` with
`1000` rows and `2000` columns, over any field; there is one. The least `k` such that `A` is a product
`B C`, where `B` has `k` columns and `C` has `k` rows, is `5`. So for the least `k` the matrix `B` has
`5000` entries and `C` has `10000`, together `15000`, and `A` has two million. -/
theorem numbers_to_store (K : Type u) [Field K] :
    (∃ A : Matrix (Fin 1000) (Fin 2000) K, A.rank = 5) ∧
    ∀ A : Matrix (Fin 1000) (Fin 2000) K, A.rank = 5 →
      IsLeast {k : ℕ | ∃ (B : Matrix (Fin 1000) (Fin k) K) (C : Matrix (Fin k) (Fin 2000) K),
        A = B * C} 5 ∧
      ∀ k : ℕ, IsLeast {k : ℕ | ∃ (B : Matrix (Fin 1000) (Fin k) K)
          (C : Matrix (Fin k) (Fin 2000) K), A = B * C} k →
        Fintype.card (Fin 1000 × Fin k) = 5000 ∧
        Fintype.card (Fin k × Fin 2000) = 10000 ∧
        Fintype.card (Fin 1000 × Fin k) + Fintype.card (Fin k × Fin 2000) = 15000 ∧
        Fintype.card (Fin 1000 × Fin 2000) = 2000000 := by
  refine ⟨exists_rank K (by norm_num) (by norm_num), fun A hA => ?_⟩
  have h5 : IsLeast {k : ℕ | ∃ (B : Matrix (Fin 1000) (Fin k) K)
      (C : Matrix (Fin k) (Fin 2000) K), A = B * C} 5 := by
    constructor
    · have h := exists_factorisation A
      rw [hA] at h
      exact h
    · rintro k ⟨B, C, h⟩
      rw [← hA, h]
      exact rank_mul_le_width B C
  refine ⟨h5, fun k hk => ?_⟩
  obtain rfl := hk.unique h5
  simp

/-! ### Rows and columns -/

/-- Drill `dev.lin.rank.rows.thousand-rows/four-dimensions`. Let `A` have `5` rows and `7` columns over
any field `K`, and let the solutions of `A x = 0` form a space of dimension `4`; there is such a matrix.
Then the span of the rows has dimension `3`, the space of all `y` with `y A = 0` has dimension `2`, and
whenever a basis of the span of the columns is completed to a basis of `K⁵`, exactly `2` vectors are
added; it can always be completed. The other parts are the explanation: the rank is `3`, and `3` of the
rows are independent and span all rows. -/
theorem four_dimensions (K : Type u) [Field K] :
    (∃ A : Matrix (Fin 5) (Fin 7) K, finrank K (LinearMap.ker A.mulVecLin) = 4) ∧
    ∀ A : Matrix (Fin 5) (Fin 7) K, finrank K (LinearMap.ker A.mulVecLin) = 4 →
      finrank K (span K (Set.range A.row)) = 3 ∧
      finrank K (LinearMap.ker A.vecMulLinear) = 2 ∧
      (∀ (ι : Type v) (κ : Type w) (b : Basis ι K (span K (Set.range A.col)))
        (d : Basis (ι ⊕ κ) K (Fin 5 → K)), (∀ i, d (Sum.inl i) = b i) → Nat.card κ = 2) ∧
      (∀ (ι : Type v) (b : Basis ι K (span K (Set.range A.col))),
        ∃ (κ : Type u) (d : Basis (ι ⊕ κ) K (Fin 5 → K)), ∀ i, d (Sum.inl i) = b i) ∧
      A.rank = 3 ∧
      finrank K (span K (Set.range A.col)) = 3 ∧
      ∃ f : Fin 3 → Fin 5, LinearIndependent K (A.row ∘ f) ∧
        span K (Set.range (A.row ∘ f)) = span K (Set.range A.row) := by
  have key : ∀ A : Matrix (Fin 5) (Fin 7) K,
      A.rank + finrank K (LinearMap.ker A.mulVecLin) = 7 := by
    intro A
    rw [← finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker]
    simp
  constructor
  · obtain ⟨A, hA⟩ := exists_rank K (m := 5) (n := 7) (r := 3) (by norm_num) (by norm_num)
    exact ⟨A, by have := key A; omega⟩
  intro A hA
  have hr : A.rank = 3 := by have := key A; omega
  have hrow : finrank K (span K (Set.range A.row)) = 3 := by
    rw [finrank_span_range_row, hr]
  have hcol : finrank K (span K (Set.range A.col)) = 3 := by rw [finrank_span_range_col, hr]
  refine ⟨hrow, ?_, fun ι κ b d _ => ?_, fun ι b => ?_, hr, hcol, ?_⟩
  · have h := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
    rw [range_vecMulLinear, hrow, finrank_fin_fun] at h
    omega
  · have : Finite (ι ⊕ κ) := Module.Finite.finite_basis d
    have : Finite ι := Finite.sum_left κ
    have : Finite κ := Finite.sum_right ι
    have h1 := finrank_eq_nat_card_basis b
    have h2 := finrank_eq_nat_card_basis d
    rw [hcol] at h1
    rw [finrank_fin_fun, Nat.card_sum] at h2
    omega
  · have hi : LinearIndependent K (fun i => (b i : Fin 5 → K)) :=
      b.linearIndependent.map' (Submodule.subtype _) (ker_subtype _)
    refine ⟨_, Basis.sumExtend hi, fun i => ?_⟩
    simp only [Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
    rfl
  · have h := exists_fun_fin_finrank_span_eq K (Set.range A.row)
    rw [hrow] at h
    obtain ⟨g, hg, hs, hi⟩ := h
    choose f hf using hg
    have e : A.row ∘ f = g := funext hf
    exact ⟨f, by rwa [e], by rw [e, hs]⟩

/-- Drill `dev.lin.rank.rows.thousand-rows/from-rows-to-columns`. The first four parts hold for every
matrix over every field.

* If all rows are combinations of two vectors, then so are all columns. If the two vectors are rows of
  the matrix, then two columns of the matrix are enough, and they can be taken different as soon as
  there are two columns.
* If a square matrix has independent rows, then its columns are independent, and its rank is the number
  of its rows.
* The span of the rows and that of the columns have the same dimension.
* The hypothesis of the first option says that the row rank is at most `2`.

The last two parts refute the other options over every field: a matrix with one row and two columns that
are not both `0` has independent rows and dependent columns, and such a matrix exists; and for the square
matrix with the rows `0, 1` and `0, 0` the two spans are different. -/
theorem from_rows_to_columns (K : Type u) [Field K] :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
      ((∃ x y : Fin n → K, ∀ i, A.row i ∈ span K {x, y}) →
        ∃ x y : Fin m → K, ∀ j, A.col j ∈ span K {x, y}) ∧
      ((∃ i i', ∀ k, A.row k ∈ span K {A.row i, A.row i'}) →
        (0 < n → ∃ j j', ∀ l, A.col l ∈ span K {A.col j, A.col j'}) ∧
        (2 ≤ n → ∃ j j', j ≠ j' ∧ ∀ l, A.col l ∈ span K {A.col j, A.col j'}))) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), LinearIndependent K A.row →
      LinearIndependent K A.col ∧ A.rank = n) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
      finrank K (span K (Set.range A.row)) = finrank K (span K (Set.range A.col))) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
      (∃ x y : Fin n → K, ∀ i, A.row i ∈ span K {x, y}) ↔
        finrank K (span K (Set.range A.row)) ≤ 2) ∧
    ((∃ A : Matrix (Fin 1) (Fin 2) K, ¬ (A.col 0 = 0 ∧ A.col 1 = 0)) ∧
      ∀ A : Matrix (Fin 1) (Fin 2) K, ¬ (A.col 0 = 0 ∧ A.col 1 = 0) →
        LinearIndependent K A.row ∧ ¬ LinearIndependent K A.col) ∧
    span K (Set.range (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K).row) ≠
      span K (Set.range (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K).col) := by
  have dims : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
      finrank K (span K (Set.range A.row)) = finrank K (span K (Set.range A.col)) := by
    intro m n A
    rw [finrank_span_range_row, finrank_span_range_col]
  have two : ∀ (V : Type u) [AddCommGroup V] [Module K V] (n : ℕ) (a : Fin n → V),
      finrank K (span K (Set.range a)) ≤ 2 → ∃ x y : V, ∀ l, a l ∈ span K {x, y} := by
    intro V _ _ n a h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, fun l => l.elim0⟩
    · obtain ⟨j, j', hj⟩ := two_places a hn h
      exact ⟨_, _, hj⟩
  refine ⟨fun m n A => ⟨?_, ?_⟩, fun n A h => ?_, dims, fun m n A => ⟨?_, two _ _ _⟩,
    ⟨⟨!![1, 0], fun h => ?_⟩, fun A hA => ⟨?_, fun h => ?_⟩⟩, fun h => ?_⟩
  · rintro ⟨x, y, h⟩
    exact two _ _ _ (dims m n A ▸ finrank_le_two _ x y h)
  · rintro ⟨i, i', h⟩
    have h2 : finrank K (span K (Set.range A.col)) ≤ 2 := dims m n A ▸ finrank_le_two _ _ _ h
    refine ⟨fun hn => two_places _ hn h2, fun hn => ?_⟩
    obtain ⟨j, j', hj⟩ := two_places _ (by omega) h2
    by_cases e : j = j'
    · subst e
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨t, ht⟩ := exists_ne j
      exact ⟨j, t, ht.symm, fun l => span_mono (by simp) (hj l)⟩
    · exact ⟨j, j', e, hj⟩
  · have hu := linearIndependent_row_iff_isUnit.1 h
    exact ⟨linearIndependent_col_iff_isUnit.2 hu, by simpa using rank_of_isUnit A hu⟩
  · rintro ⟨x, y, h⟩
    exact finrank_le_two _ x y h
  · simpa using congrFun h.1 0
  · rw [linearIndependent_unique_iff]
    intro h0
    refine hA ⟨?_, ?_⟩ <;> ext i <;> fin_cases i
    · exact congrFun h0 0
    · exact congrFun h0 1
  · have := h.fintype_card_le_finrank
    simp at this
  · have hm : (![0, 1] : Fin 2 → K) ∈
        span K (Set.range (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K).row) :=
      subset_span ⟨0, by ext i; fin_cases i <;> rfl⟩
    rw [h] at hm
    have hle : span K (Set.range (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K).col) ≤
        LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 1) := by
      rw [span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> simp
    simpa using hle hm

end Arche.Drills.Items.ThousandRows
