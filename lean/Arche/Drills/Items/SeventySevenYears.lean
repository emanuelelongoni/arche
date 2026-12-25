import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.SeventySevenYears

/-!
Certificates for the drills of `library/drills/dev.lin.det.clever.seventy-seven-years.yaml`.

`!![a, b; c, d]` is the matrix with the rows `(a, b)` and `(c, d)`. In Lean rows and columns are counted
from `0`; the docstrings count them from `1`, as the drills do.
-/

open Matrix Polynomial

/-! ### Make zeros -/

/-- `B` comes from `A` by adding `c` times row `j` to the other row `i`. -/
def AddRow {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (c : ℤ) : Prop :=
  i ≠ j ∧ B = A.updateRow i (A i + c • A j)

/-- Drill `dev.lin.det.clever.seventy-seven-years/three-by-three`. The two determinants are `5` and `-6`.
The other parts are the explanation. For the first matrix: subtracting the first row twice from the second
and once from the third, and then the second from the third, gives the matrices named there; such a step
never changes a determinant; and the last matrix has the determinant `1 · 1 · 5 = 5`. For the second:
exchanging the first two rows gives the triangular matrix with the diagonal `1, 2, 3`; its determinant is
`6`; and an exchange of two different rows changes the sign. -/
theorem three_by_three :
    ((!![1, 3, 2; 2, 7, 5; 1, 4, 8] : Matrix (Fin 3) (Fin 3) ℤ).det = 5 ∧
      (!![0, 2, 7; 1, 5, 4; 0, 0, 3] : Matrix (Fin 3) (Fin 3) ℤ).det = -6) ∧
    (AddRow !![1, 3, 2; 2, 7, 5; 1, 4, 8] !![1, 3, 2; 0, 1, 1; 1, 4, 8] 1 0 (-2) ∧
      AddRow !![1, 3, 2; 0, 1, 1; 1, 4, 8] !![1, 3, 2; 0, 1, 1; 0, 1, 6] 2 0 (-1) ∧
      AddRow !![1, 3, 2; 0, 1, 1; 0, 1, 6] !![1, 3, 2; 0, 1, 1; 0, 0, 5] 2 1 (-1) ∧
      (!![1, 3, 2; 0, 1, 1; 0, 0, 5] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 * 1 * 5) ∧
    (∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (c : ℤ), AddRow A B i j c → B.det = A.det) ∧
    ((!![0, 2, 7; 1, 5, 4; 0, 0, 3] : Matrix (Fin 3) (Fin 3) ℤ).submatrix (Equiv.swap 0 1) id =
        !![1, 5, 4; 0, 2, 7; 0, 0, 3] ∧
      (!![1, 5, 4; 0, 2, 7; 0, 0, 3] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 * 2 * 3) ∧
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n), i ≠ j →
      (A.submatrix (Equiv.swap i j) id).det = -A.det := by
  refine ⟨⟨by simp [det_fin_three], by simp [det_fin_three]⟩,
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by simp [det_fin_three]⟩,
    ?_, ⟨by decide, by simp [det_fin_three]⟩, fun A i j h => ?_⟩
  · rintro n A B i j c ⟨h, rfl⟩
    exact det_updateRow_add_smul_self A h c
  · rw [det_permute, Equiv.Perm.sign_swap h]
    simp

/-- The matrix `A` with the rows `i` and `j` exchanged. -/
def exchange {n : ℕ} (i j : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A.submatrix (Equiv.swap i j) id

/-- An exchange of two different rows changes the sign of the determinant. -/
lemma det_exchange {n : ℕ} {i j : Fin n} (h : i ≠ j) (A : Matrix (Fin n) (Fin n) ℝ) :
    (exchange i j A).det = -A.det := by
  rw [exchange, det_permute, Equiv.Perm.sign_swap h]
  simp

/-- The step `f` gives a matrix of determinant `6` from every matrix of determinant `6`. -/
def KeepsSix {n : ℕ} (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ A, A.det = 6 → (f A).det = 6

/-- Drill `dev.lin.det.clever.seventy-seven-years/steps-and-determinant`, for real matrices of every size
`n + 2`, so that there are a first and a second row. Adding three times the first row to the second keeps
the determinant `6`, and so do two exchanges, each of any two different rows, and the transposed matrix.
Exchanging the first two rows does not, nor does replacing the second row by its double plus the first.
The other parts are the explanation, for every matrix `A`: adding any multiple of a row to another changes
nothing, one exchange changes the sign, so that `6` becomes `-6`, and the last step doubles the
determinant. There is a matrix of determinant `6` in each of these sizes. -/
theorem steps_and_determinant (n : ℕ) :
    (KeepsSix (n := n + 2) (fun A => A.updateRow 1 (A 1 + (3 : ℝ) • A 0)) ∧
      ¬ KeepsSix (n := n + 2) (exchange 0 1) ∧
      (∀ i j k l : Fin (n + 2), i ≠ j → k ≠ l → KeepsSix fun A => exchange k l (exchange i j A)) ∧
      KeepsSix (n := n + 2) (fun A => Aᵀ) ∧
      ¬ KeepsSix (n := n + 2) (fun A => A.updateRow 1 ((2 : ℝ) • A 1 + A 0))) ∧
    (∀ (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (i j : Fin (n + 2)), i ≠ j →
      (∀ c : ℝ, (A.updateRow i (A i + c • A j)).det = A.det) ∧
      (exchange i j A).det = -A.det ∧ (A.det = 6 → (exchange i j A).det = -6) ∧
      (A.updateRow i ((2 : ℝ) • A i + A j)).det = 2 * A.det) ∧
    ∃ A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A.det = 6 := by
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by simp
  have double (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) {i j : Fin (n + 2)} (h : i ≠ j) :
      (A.updateRow i ((2 : ℝ) • A i + A j)).det = 2 * A.det := by
    rw [det_updateRow_add, det_updateRow_smul, updateRow_eq_self, det_updateRow_eq_zero h.symm, add_zero]
  have ex : ∃ A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A.det = 6 :=
    ⟨updateRow 1 0 ((6 : ℝ) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) 0), by
      rw [det_updateRow_smul, updateRow_eq_self, det_one, mul_one]⟩
  obtain ⟨M, hM⟩ := ex
  refine ⟨⟨fun A h => ?_, fun h => ?_, fun i j k l hij hkl A h => ?_, fun A h => ?_, fun h => ?_⟩,
    fun A i j h => ⟨det_updateRow_add_smul_self A h, det_exchange h A,
      fun h6 => by rw [det_exchange h, h6], double A h⟩, M, hM⟩
  · exact (det_updateRow_add_smul_self A h10 3).trans h
  · have := h M hM
    rw [det_exchange h10.symm, hM] at this
    norm_num at this
  · change (exchange k l (exchange i j A)).det = 6
    rw [det_exchange hkl, det_exchange hij, h, neg_neg]
  · exact (det_transpose A).trans h
  · have := (double M h10).symm.trans (h M hM)
    rw [hM] at this
    norm_num at this

/-! ### Powers and values -/

/-- The square matrix whose row `i` consists of the powers `1, x, x², …` of the number `x i`. -/
def powers {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => x i ^ (j : ℕ)

/-- The determinant of a matrix of powers is the product of all differences, later minus earlier. -/
lemma det_powers {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    (powers x).det = ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) :=
  det_vandermonde x

/-- Drill `dev.lin.det.clever.seventy-seven-years/product-of-differences`. The three determinants are `2`,
`-2` and `240`. The other parts are the explanation and the note, over every commutative ring: the
determinant is the product of all differences, each time a later number minus an earlier one; an exchange
of two of the numbers changes its sign; it does not change if the same number is added to all of them; and
the products of the differences in the first and the third matrix. -/
theorem product_of_differences :
    ((powers ![(1 : ℤ), 2, 3]).det = 2 ∧ (powers ![(2 : ℤ), 1, 3]).det = -2 ∧
      (powers ![(2 : ℤ), 3, 5, 7]).det = 240) ∧
    (∀ {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R),
      (powers x).det = ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) ∧
      (∀ i j : Fin n, i ≠ j → (powers (x ∘ Equiv.swap i j)).det = -(powers x).det) ∧
      ∀ c : R, (powers fun i => x i + c).det = (powers x).det) ∧
    ((2 - 1) * (3 - 1) * (3 - 2) = (1 * 2 * 1 : ℤ) ∧ (1 * 2 * 1 : ℤ) = 2 ∧
      (3 - 2) * (5 - 2) * (7 - 2) * (5 - 3) * (7 - 3) * (7 - 5) = (1 * 3 * 5 * 2 * 4 * 2 : ℤ) ∧
      (1 * 3 * 5 * 2 * 4 * 2 : ℤ) = 240) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x => ⟨det_powers x, fun i j h => ?_, fun c => ?_⟩, by norm_num⟩
  · rw [det_powers]; decide
  · rw [det_powers]; decide
  · rw [det_powers]; decide
  · have : powers (x ∘ Equiv.swap i j) = (powers x).submatrix (Equiv.swap i j) id := rfl
    rw [this, det_permute, Equiv.Perm.sign_swap h]
    simp
  · simp only [det_powers, add_sub_add_right_eq_sub]

/-- Two polynomials of degree less than `n` with the same values at `n` different points are equal. -/
lemma eq_of_values {K : Type*} [Field K] {n : ℕ} {x : Fin n → K} (hx : Function.Injective x) {p q : K[X]}
    (hp : p.degree < n) (hq : q.degree < n) (h : ∀ i, p.eval (x i) = q.eval (x i)) : p = q :=
  Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hx.injOn (by simpa using hp)
    (by simpa using hq) fun i _ => h i

/-- Drill `dev.lin.det.clever.seventy-seven-years/next-value`. A real polynomial `p` of degree at most `2`
with `p(0) = 1`, `p(1) = 3`, `p(2) = 7` has `p(3) = 13`, and one of degree at most `3` with the value `-5`
at `1, 2, 3, 4` has `p(100) = -5`. The other parts are the explanation and the note: the polynomials with
these properties are exactly `X² + X + 1` and the constant `-5`; and over every field two polynomials of
degree less than `n` with the same values at `n` different points are equal. -/
theorem next_value :
    (∀ p : ℝ[X], p.degree ≤ 2 → p.eval 0 = 1 → p.eval 1 = 3 → p.eval 2 = 7 → p.eval 3 = 13) ∧
    (∀ p : ℝ[X], p.degree ≤ 3 → p.eval 1 = -5 → p.eval 2 = -5 → p.eval 3 = -5 → p.eval 4 = -5 →
      p.eval 100 = -5) ∧
    (∀ p : ℝ[X], (p.degree ≤ 2 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3 ∧ p.eval 2 = 7) ↔ p = X ^ 2 + X + 1) ∧
    (∀ p : ℝ[X], (p.degree ≤ 3 ∧ p.eval 1 = -5 ∧ p.eval 2 = -5 ∧ p.eval 3 = -5 ∧ p.eval 4 = -5) ↔
      p = C (-5)) ∧
    ∀ {K : Type*} [Field K] {n : ℕ} (x : Fin n → K), Function.Injective x → ∀ p q : K[X],
      p.degree < n → q.degree < n → (∀ i, p.eval (x i) = q.eval (x i)) → p = q := by
  have d2 : (X ^ 2 + X + 1 : ℝ[X]).degree ≤ 2 := by compute_degree
  have d3 : (C (-5) : ℝ[X]).degree ≤ 3 := degree_C_le.trans (by norm_num)
  have h2 (p : ℝ[X]) :
      (p.degree ≤ 2 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3 ∧ p.eval 2 = 7) ↔ p = X ^ 2 + X + 1 := by
    constructor
    · rintro ⟨hd, h0, h1, h2⟩
      refine eq_of_values (n := 3) (x := ![0, 1, 2]) ?_ (hd.trans_lt (by norm_num))
        (d2.trans_lt (by norm_num)) fun i => ?_
      · intro i j
        fin_cases i <;> fin_cases j <;> simp
      · fin_cases i <;> simp [h0, h1, h2] <;> norm_num
    · rintro rfl
      exact ⟨d2, by norm_num, by norm_num, by norm_num⟩
  have h3 (p : ℝ[X]) : (p.degree ≤ 3 ∧ p.eval 1 = -5 ∧ p.eval 2 = -5 ∧ p.eval 3 = -5 ∧
      p.eval 4 = -5) ↔ p = C (-5) := by
    constructor
    · rintro ⟨hd, h1, h2, h3, h4⟩
      refine eq_of_values (n := 4) (x := ![1, 2, 3, 4]) ?_ (hd.trans_lt (by norm_num))
        (d3.trans_lt (by norm_num)) fun i => ?_
      · intro i j
        fin_cases i <;> fin_cases j <;> norm_num
      · fin_cases i <;> simp [h1, h2, h3, h4]
    · rintro rfl
      exact ⟨d3, by simp, by simp, by simp, by simp⟩
  refine ⟨fun p hd h0 h1 h2' => ?_, fun p hd h1 h2' h3' h4 => ?_, h2, h3,
    fun x hx p q hp hq h => eq_of_values hx hp hq h⟩
  · rw [(h2 p).1 ⟨hd, h0, h1, h2'⟩]
    norm_num
  · rw [(h3 p).1 ⟨hd, h1, h2', h3', h4⟩, eval_C]

/-! ### Through a larger space, or a smaller one -/

/-- The determinant of the columns `i` and `j` of `A`, in this order. -/
def columns {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 3) R) (i j : Fin 3) : R :=
  (A.submatrix id ![i, j]).det

/-- The determinant of the rows `i` and `j` of `B`, in this order. -/
def rows {R : Type*} [CommRing R] (B : Matrix (Fin 3) (Fin 2) R) (i j : Fin 3) : R :=
  (B.submatrix ![i, j] id).det

/-- Drill `dev.lin.det.clever.seventy-seven-years/sum-over-choices`. The three products are `2`, `-3` and
`4`, and `det(AB) = 3`. The other parts are the explanation: the determinants of the columns of `A` and of
the rows of `B`, the matrix `AB`, the sum; and that for all matrices of these sizes over a commutative ring
`det(AB)` is the sum of the three products. -/
theorem sum_over_choices :
    let A : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, 2; 0, 1, 3]
    let B : Matrix (Fin 3) (Fin 2) ℤ := !![1, 1; 0, 2; 1, 0]
    (columns A 0 1 * rows B 0 1 = 2 ∧ columns A 0 2 * rows B 0 2 = -3 ∧
      columns A 1 2 * rows B 1 2 = 4 ∧ (A * B).det = 3) ∧
    ((columns A 0 1 = 1 ∧ rows B 0 1 = 2) ∧ (columns A 0 2 = 3 ∧ rows B 0 2 = -1) ∧
      (columns A 1 2 = -2 ∧ rows B 1 2 = -2)) ∧
    (2 + -3 + 4 = (3 : ℤ) ∧ A * B = !![3, 1; 3, 2] ∧ (3 * 2 - 1 * 3 : ℤ) = 3) ∧
    ∀ {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 3) R) (B : Matrix (Fin 3) (Fin 2) R),
      (A * B).det = columns A 0 1 * rows B 0 1 + columns A 0 2 * rows B 0 2 +
        columns A 1 2 * rows B 1 2 := by
  intro A B
  have hA : columns A 0 1 = 1 ∧ columns A 0 2 = 3 ∧ columns A 1 2 = -2 := by
    decide
  have hB : rows B 0 1 = 2 ∧ rows B 0 2 = -1 ∧ rows B 1 2 = -2 := by
    decide
  have hAB : A * B = !![3, 1; 3, 2] := by decide
  obtain ⟨a1, a2, a3⟩ := hA
  obtain ⟨b1, b2, b3⟩ := hB
  refine ⟨⟨by rw [a1, b1]; norm_num, by rw [a2, b2]; norm_num, by rw [a3, b3]; norm_num,
    by rw [hAB, det_fin_two_of]; norm_num⟩, ⟨⟨a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩, ⟨by norm_num, hAB, by norm_num⟩,
    fun A B => ?_⟩
  simp only [columns, rows, det_fin_two, Matrix.mul_apply, Fin.sum_univ_three, submatrix_apply, id, cons_val_zero,
    cons_val_one]
  ring

/-- For `A` with `3` rows and `2` columns and `B` with `2` rows and `3` columns, `det(AB) = 0`. -/
lemma det_through_two {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 2) R)
    (B : Matrix (Fin 2) (Fin 3) R) : (A * B).det = 0 := by
  simp only [det_fin_three, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Drill `dev.lin.det.clever.seventy-seven-years/too-small`. No: there are no real matrices `A` with `3`
rows and `2` columns and `B` with `2` rows and `3` columns such that `det(AB)` is not `0`. The other parts
are the explanation: there is no set of three of two columns; and `B` sends some vector other than `0` to
`0`, and `AB` sends the same vector to `0`. -/
theorem too_small :
    (¬ ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ), (A * B).det ≠ 0) ∧
    (¬ ∃ S : Finset (Fin 2), S.card = 3) ∧
    ∀ (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ),
      ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ B *ᵥ x = 0 ∧ (A * B) *ᵥ x = 0 := by
  refine ⟨fun ⟨A, B, h⟩ => h (det_through_two A B), by decide, fun A B => ?_⟩
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := B.mulVecLin) (by simp))
  have hB : B *ᵥ x = 0 := by simpa using hx
  exact ⟨x, h0, hB, by rw [← mulVec_mulVec, hB, mulVec_zero]⟩

/-! ### In the other order -/

/-- The square matrix of size `n` with `d` on the diagonal and `1` in all other places. -/
def constant (n : ℕ) (d : ℤ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if i = j then d else 1

/-- `c` times the identity matrix plus a column times a row, over every commutative ring. -/
lemma det_scalar_add {R : Type*} [CommRing R] {n : ℕ} (c : R) (u v : Fin n → R) :
    (c • (1 : Matrix (Fin n) (Fin n) R) + vecMulVec u v).det = c ^ n + c ^ (n - 1) * (v ⬝ᵥ u) := by
  have h := congrArg (Polynomial.eval c) (charpoly_vecMulVec (-u) v)
  rw [eval_charpoly] at h
  have e : scalar (Fin n) c - vecMulVec (-u) v = c • (1 : Matrix (Fin n) (Fin n) R) + vecMulVec u v := by
    rw [neg_vecMulVec, sub_neg_eq_add, scalar_apply, smul_one_eq_diagonal]
  rw [e] at h
  rw [h, dotProduct_comm v u]
  simp [mul_comm]

/-- Drill `dev.lin.det.clever.seventy-seven-years/constant-matrices`. The three determinants are `6`, `48`
and `4`. The other parts are the explanation: the matrix with `c + 1` on the diagonal is `c` times the
identity matrix plus the column of ones times the row of ones; the determinant of the identity matrix plus
a column times a row is `1` plus the number that the other order gives, and with `c` times the identity
matrix it is `c ^ n + c ^ (n - 1)` times that number, over every commutative ring; for ones this number is
`n`; and the three calculations. -/
theorem constant_matrices :
    ((constant 5 2).det = 6 ∧ (constant 4 3).det = 48 ∧ (constant 5 0).det = 4) ∧
    (∀ (n : ℕ) (c : ℤ),
      constant n (c + 1) = c • (1 : Matrix (Fin n) (Fin n) ℤ) + vecMulVec (fun _ => 1) (fun _ => 1) ∧
      (constant n (c + 1)).det = c ^ n + c ^ (n - 1) * n) ∧
    (∀ {R : Type*} [CommRing R] {n : ℕ} (u v : Fin n → R),
      (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u ∧
      ∀ c : R, (c • (1 : Matrix (Fin n) (Fin n) R) + vecMulVec u v).det =
        c ^ n + c ^ (n - 1) * (v ⬝ᵥ u)) ∧
    ((1 + 5 : ℤ) = 6 ∧ (2 ^ 4 + 2 ^ 3 * 4 : ℤ) = 48 ∧ ((-1) ^ 5 + (-1) ^ 4 * 5 : ℤ) = 4) := by
  have e (n : ℕ) (c : ℤ) : constant n (c + 1) =
      c • (1 : Matrix (Fin n) (Fin n) ℤ) + vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply]
    by_cases h : i = j <;> simp [constant, h]
  have d (n : ℕ) (c : ℤ) : (constant n (c + 1)).det = c ^ n + c ^ (n - 1) * n := by
    rw [e, det_scalar_add]
    simp [dotProduct]
  refine ⟨⟨by rw [← one_add_one_eq_two, d]; norm_num, by rw [← two_add_one_eq_three, d]; norm_num,
    by rw [← neg_add_cancel (1 : ℤ), d]; norm_num⟩,
    fun n c => ⟨e n c, d n c⟩, fun u v => ⟨?_, fun c => det_scalar_add c u v⟩, by norm_num⟩
  simpa using det_scalar_add 1 u v

/-- For `A` with `2` rows and `3` columns and `B` with `3` rows and `2` columns, `det(2I + BA)` is twice
`det(2I + AB)`. -/
lemma det_two_add (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ) :
    ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + B * A).det =
      2 * ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A * B).det := by
  simp [det_fin_three, det_fin_two, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- Drill `dev.lin.det.clever.seventy-seven-years/true-for-all-shapes`. For real matrices `A` with `2` rows
and `3` columns and `B` with `3` rows and `2` columns, the second and the third equation hold for all `A`
and `B`, the first and the fourth do not. The other parts are the explanation: `det(I + AB) = det(I + BA)`
for all sizes `m` and `n`, and the third equation is this one for `-A` and `B`; `det(BA)` is always `0`;
there are `A` and `B` with `AB = I`; and for all of these `det(AB) = 1`, `det(2I + AB) = 9` and
`det(2I + BA) = 18`. -/
theorem true_for_all_shapes :
    ((¬ ∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ), (A * B).det = (B * A).det) ∧
      (∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ),
        (1 + A * B).det = (1 + B * A).det) ∧
      (∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ),
        (1 - A * B).det = (1 - B * A).det) ∧
      ¬ ∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ),
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A * B).det =
          ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + B * A).det) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
      (1 + A * B).det = (1 + B * A).det ∧ 1 - A * B = 1 + -A * B ∧ 1 - B * A = 1 + B * -A) ∧
    (∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ), (B * A).det = 0) ∧
    (∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ), A * B = 1) ∧
    ∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ), A * B = 1 →
      (A * B).det = 1 ∧ ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A * B).det = 9 ∧
        ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + B * A).det = 18 := by
  have ex : ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ), A * B = 1 := by
    refine ⟨!![1, 0, 0; 0, 1, 0], !![1, 0; 0, 1; 0, 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have val (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ) (h : A * B = 1) :
      (A * B).det = 1 ∧ ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A * B).det = 9 ∧
        ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + B * A).det = 18 := by
    have h9 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A * B).det = 9 := by
      rw [h, det_fin_two]
      simp
      norm_num
    exact ⟨by rw [h, det_one], h9, by rw [det_two_add, h9]; norm_num⟩
  obtain ⟨A₀, B₀, h₀⟩ := ex
  obtain ⟨v1, v9, v18⟩ := val A₀ B₀ h₀
  refine ⟨⟨fun h => ?_, fun A B => det_one_add_mul_comm A B, fun A B => det_one_sub_mul_comm A B,
    fun h => ?_⟩, fun A B => ⟨det_one_add_mul_comm A B, by rw [Matrix.neg_mul, sub_eq_add_neg],
      by rw [Matrix.mul_neg, sub_eq_add_neg]⟩, fun A B => det_through_two B A, ⟨A₀, B₀, h₀⟩, val⟩
  · have := h A₀ B₀
    rw [v1, det_through_two] at this
    exact one_ne_zero this
  · have := h A₀ B₀
    rw [v9, v18] at this
    norm_num at this

end Arche.Drills.Items.SeventySevenYears
