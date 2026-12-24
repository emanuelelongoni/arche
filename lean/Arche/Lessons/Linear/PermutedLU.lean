import Arche.Lessons.Linear.Pivots
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-! Every invertible matrix has an LU factorisation after a reordering of its rows. -/

set_option autoImplicit false

namespace Arche.Lessons.Linear.PermutedLU

open Matrix Arche.Pivots

variable {K : Type*} [Field K] {n : ℕ}

/-- Exactly one `1` in each row and in each column, and zeros elsewhere. -/
def IsPermutation (P : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i, ∃ j, ∀ l, P i l = if l = j then 1 else 0) ∧
  (∀ j, ∃ i, ∀ l, P l j = if l = i then 1 else 0)

/-- Exchange the rows `i` and `j`. -/
def swapRows (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  (A.updateRow i (A j)).updateRow j (A i)

/-- `Made s P`: the matrix `P` is made from the identity matrix by `s` exchanges of two rows. -/
inductive Made : ℕ → Matrix (Fin n) (Fin n) K → Prop
  | one : Made 0 1
  | swap {s P} (i j : Fin n) (ne : i ≠ j) : Made s P → Made (s + 1) (swapRows P i j)

omit [Field K] in
lemma swapRows_apply (A : Matrix (Fin n) (Fin n) K) (i j a b : Fin n) :
    swapRows A i j a b = A (Equiv.swap i j a) b := by
  rw [swapRows, updateRow_apply, updateRow_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- The matrix of a permutation, by entries. -/
lemma perm_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix K i j = if j = σ i then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

/-- The matrices of the definition are the matrices of permutations. -/
lemma isPermutation_iff (P : Matrix (Fin n) (Fin n) K) :
    IsPermutation P ↔ ∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix K := by
  constructor
  · rintro ⟨row, col⟩
    choose f hf using row
    have inj : Function.Injective f := by
      intro a b e
      obtain ⟨i, hi⟩ := col (f a)
      have ha : a = i := by
        by_contra ne
        simpa [hf, ne] using hi a
      have hb : b = i := by
        by_contra ne
        simpa [hf, ne, e] using hi b
      rw [ha, hb]
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
    ext i j
    rw [perm_apply, hf]
    rfl
  · rintro ⟨σ, rfl⟩
    refine ⟨fun i => ⟨σ i, perm_apply σ i⟩, fun j => ⟨σ.symm j, fun l => ?_⟩⟩
    rw [perm_apply]
    simp only [Equiv.eq_symm_apply, eq_comm]

/-- `PA` has the rows of `A` in another order. -/
theorem rows {P : Matrix (Fin n) (Fin n) K} (p : IsPermutation P) :
    ∃ σ : Equiv.Perm (Fin n), ∀ A : Matrix (Fin n) (Fin n) K, ∀ i, (P * A) i = A (σ i) := by
  obtain ⟨σ, rfl⟩ := (isPermutation_iff P).mp p
  refine ⟨σ, fun A i => funext fun j => ?_⟩
  simp [Matrix.mul_apply]

lemma isPermutation_mul {P Q : Matrix (Fin n) (Fin n) K} (p : IsPermutation P)
    (q : IsPermutation Q) : IsPermutation (P * Q) := by
  obtain ⟨σ, rfl⟩ := (isPermutation_iff P).mp p
  obtain ⟨τ, rfl⟩ := (isPermutation_iff Q).mp q
  exact (isPermutation_iff _).mpr ⟨τ * σ, (permMatrix_mul τ σ).symm⟩

lemma isPermutation_one : IsPermutation (1 : Matrix (Fin n) (Fin n) K) :=
  (isPermutation_iff 1).mpr ⟨1, permMatrix_one.symm⟩

lemma swap_perm (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    swapRows (σ.permMatrix K) i j = (σ * Equiv.swap i j).permMatrix K := by
  ext a b
  rw [swapRows_apply, perm_apply, perm_apply, Equiv.Perm.mul_apply]

/-- Exchanges of rows of the identity matrix make permutation matrices, and all of them. -/
lemma made_iff (P : Matrix (Fin n) (Fin n) K) : IsPermutation P ↔ ∃ s, Made s P := by
  constructor
  · intro p
    obtain ⟨σ, rfl⟩ := (isPermutation_iff P).mp p
    induction σ using Equiv.Perm.swap_induction_on' with
    | one => exact ⟨0, by rw [permMatrix_one]; exact .one⟩
    | mul_swap f x y ne ih =>
      obtain ⟨s, h⟩ := ih ((isPermutation_iff _).mpr ⟨f, rfl⟩)
      exact ⟨s + 1, by rw [← swap_perm]; exact h.swap x y ne⟩
  · rintro ⟨s, h⟩
    induction h with
    | one => exact isPermutation_one
    | swap i j _ _ ih =>
      obtain ⟨σ, rfl⟩ := (isPermutation_iff _).mp ih
      exact (isPermutation_iff _).mpr ⟨_, swap_perm σ i j⟩

lemma swapRows_mul (P A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    swapRows P i j * A = swapRows (P * A) i j := by
  ext a b
  simp only [Matrix.mul_apply, swapRows_apply]

/-- The same exchanges make `PA` from `A`, and each changes the sign of the determinant. -/
lemma det_made {s : ℕ} {P : Matrix (Fin n) (Fin n) K} (h : Made s P)
    (A : Matrix (Fin n) (Fin n) K) : (P * A).det = (-1) ^ s * A.det := by
  induction h with
  | one => simp
  | swap i j ne _ ih =>
    rw [swapRows_mul, swapRows, exchange _ i j ne, ih, pow_succ]
    ring

/-- The matrix with the blocks `p`, `x`, `y`, `S`, where `p` is a number. -/
def blocks (p : K) (x y : Fin n → K) (S : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons p x) fun i => Fin.cons (y i) (S i))

section Blocks
variable (p : K) (x y : Fin n → K) (S : Matrix (Fin n) (Fin n) K) (i j : Fin n)
omit [Field K] in
@[simp] lemma blocks_corner : blocks p x y S 0 0 = p := rfl
omit [Field K] in
@[simp] lemma blocks_row : blocks p x y S 0 j.succ = x j := rfl
omit [Field K] in
@[simp] lemma blocks_col : blocks p x y S i.succ 0 = y i := rfl
omit [Field K] in
@[simp] lemma blocks_rest : blocks p x y S i.succ j.succ = S i j := rfl

/-- Multiply matrices that are divided into blocks. -/
lemma blocks_mul (p' : K) (x' y' : Fin n → K) (S' : Matrix (Fin n) (Fin n) K) :
    blocks p x y S * blocks p' x' y' S' =
      blocks (p * p' + x ⬝ᵥ y') (p • x' + x ᵥ* S') (p' • y + S *ᵥ y')
        (vecMulVec y x' + S * S') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec, vecMulVec_apply,
      mul_comm]
end Blocks

/-- Step 1: bring a nonzero entry to the top left corner by one exchange or none, and clear the
first column with `S = C - y x / p`. -/
lemma first {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (a : IsUnit A) :
    ∃ (s : ℕ) (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p : K) (x y : Fin n → K)
      (S : Matrix (Fin n) (Fin n) K), Made s Q ∧ p ≠ 0 ∧
      Q * A = blocks 1 0 (p⁻¹ • y) 1 * blocks p x 0 S := by
  have column : ∃ r, A r 0 ≠ 0 := by
    by_contra! zero
    exact ((isUnit_iff_isUnit_det A).mp a).ne_zero (det_eq_zero_of_column_eq_zero 0 zero)
  obtain ⟨r, nz⟩ := column
  have bring : ∃ (s : ℕ) (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) K), Made s Q ∧ (Q * A) 0 0 ≠ 0 := by
    by_cases e : r = 0
    · exact ⟨0, 1, .one, by rw [one_mul]; exact e ▸ nz⟩
    · refine ⟨1, swapRows 1 0 r, .swap 0 r (Ne.symm e) .one, ?_⟩
      rwa [swapRows_mul, one_mul, swapRows_apply, Equiv.swap_apply_left]
  obtain ⟨s, Q, made, corner⟩ := bring
  let B := Q * A
  let p := B 0 0
  let x : Fin n → K := fun j => B 0 j.succ
  let y : Fin n → K := fun i => B i.succ 0
  let C : Matrix (Fin n) (Fin n) K := of fun i j => B i.succ j.succ
  refine ⟨s, Q, p, x, y, C - p⁻¹ • vecMulVec y x, made, corner, ?_⟩
  have cut : Q * A = blocks p x y C := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  rw [cut, blocks_mul]
  have hp : p ≠ 0 := corner
  congr 1
  · simp
  · simp
  · simp [smul_smul, hp]
  · rw [one_mul, smul_vecMulVec, add_sub_cancel]

/-- Step 2: the left factor only adds multiples of the first row to lower rows. -/
lemma det_clear (p : K) (x z : Fin n → K) (S : Matrix (Fin n) (Fin n) K) :
    (blocks 1 0 z 1 * blocks p x 0 S).det = p * S.det := by
  have keep : (blocks 1 0 z 1 * blocks p x 0 S).det = (blocks p x 0 S).det := by
    refine det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 z) 0 rfl fun i j => ?_
    rw [blocks_mul]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [vecMulVec_apply, mul_comm, add_comm]
  rw [keep, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [blocks_corner, blocks_col, Pi.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl

/-- Step 2: the smaller matrix is invertible. -/
lemma smaller {s : ℕ} {A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {p : K} {x z : Fin n → K}
    {S : Matrix (Fin n) (Fin n) K} (a : IsUnit A) (q : Made s Q)
    (e : Q * A = blocks 1 0 z 1 * blocks p x 0 S) : IsUnit S := by
  have value : p * S.det = (-1) ^ s * A.det := by rw [← det_clear p x z S, ← e, det_made q]
  have nz : p * S.det ≠ 0 := by
    rw [value]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      ((isUnit_iff_isUnit_det A).mp a).ne_zero
  exact (isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul nz))

/-- Step 3: a permutation matrix with a further `1` in the top left corner. -/
lemma isPermutation_blocks {P : Matrix (Fin n) (Fin n) K} (h : IsPermutation P) :
    IsPermutation (blocks 1 0 0 P) := by
  constructor
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨0, fun l => by induction l using Fin.cases <;> simp⟩
    | succ i =>
      obtain ⟨j, hj⟩ := h.1 i
      exact ⟨j.succ, fun l => by
        induction l using Fin.cases <;> simp [hj, (Fin.succ_ne_zero j).symm]⟩
  · intro j
    induction j using Fin.cases with
    | zero => exact ⟨0, fun l => by induction l using Fin.cases <;> simp⟩
    | succ j =>
      obtain ⟨i, hi⟩ := h.2 j
      exact ⟨i.succ, fun l => by
        induction l using Fin.cases <;> simp [hi, (Fin.succ_ne_zero i).symm]⟩

/-- Step 3: factor the smaller matrix. The multipliers `y / p` are exchanged along with its rows. -/
lemma factor (hn : 1 ≤ n) : ∀ A : Matrix (Fin n) (Fin n) K, IsUnit A →
    ∃ P L U, IsPermutation P ∧ LU (P * A) L U := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro A _
    refine ⟨1, 1, A, isPermutation_one, fun i j h => ?_, by simp, fun i j h => ?_, rfl⟩
    · exact absurd (Subsingleton.elim i j) (ne_of_lt h)
    · exact absurd (Subsingleton.elim j i) (ne_of_lt h)
  | succ n _ ih =>
    intro A a
    obtain ⟨s, Q, p, x, y, S, made, _, e⟩ := first a
    obtain ⟨P', L', U', perm, low, ones, up, prod⟩ := ih S (smaller a made e)
    let P := blocks 1 0 0 P' * Q
    let L := blocks 1 0 (P' *ᵥ (p⁻¹ • y)) L'
    let U := blocks p x 0 U'
    refine ⟨P, L, U, isPermutation_mul (isPermutation_blocks perm) ((made_iff Q).mpr ⟨s, made⟩),
      ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro h
      · exact absurd h (lt_irrefl _)
      · rfl
      · exact absurd (show i.succ < 0 from h) (Fin.not_lt_zero _)
      · exact low (Fin.succ_lt_succ_iff.mp (show i.succ < j.succ from h))
    · exact Fin.cases rfl ones
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro h
      · exact absurd h (lt_irrefl _)
      · exact absurd (show j.succ < 0 from h) (Fin.not_lt_zero _)
      · rfl
      · exact up (Fin.succ_lt_succ_iff.mp (show j.succ < i.succ from h))
    · have left : P * A = blocks 1 0 (P' *ᵥ (p⁻¹ • y)) P' * blocks p x 0 S := by
        rw [show P * A = blocks 1 0 0 P' * (Q * A) from mul_assoc _ _ _, e, ← mul_assoc,
          blocks_mul 1 0 0 P']
        simp
      rw [left, blocks_mul, blocks_mul, prod]
      simp

/-- Step 4: compute `det (PA)` in two ways. -/
lemma det_value {s : ℕ} {A P L U : Matrix (Fin n) (Fin n) K} (h : LU (P * A) L U)
    (m : Made s P) : A.det = (-1) ^ s * ∏ i, U i i := by
  have right : (P * A).det = ∏ i, U i i := by
    rw [← h.2.2.2, det_mul, det_of_isLowerTriangular _ h.1, det_of_isUpperTriangular h.2.2.1,
      Finset.prod_eq_one fun i _ => h.2.1 i, one_mul]
  rw [← right, det_made m, ← mul_assoc, ← mul_pow]
  simp

/-- Step 5: the two printed products, one for each order of the rows of the matrix with rows
`(1, 0)` and `(1, 1)`. -/
lemma twoOrders (K : Type*) [Field K] :
    let A : Matrix (Fin 2) (Fin 2) K := !![1, 0; 1, 1]
    let X : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
    IsPermutation (1 : Matrix (Fin 2) (Fin 2) K) ∧ IsPermutation X ∧ 1 ≠ X ∧ IsUnit A ∧
    1 * A = !![1, 0; 1, 1] ∧ LU (1 * A) !![1, 0; 1, 1] !![1, 0; 0, 1] ∧
    X * A = !![1, 1; 1, 0] ∧ LU (X * A) !![1, 0; 1, 1] !![1, 1; 0, -1] := by
  intro A X
  have x : X = swapRows 1 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, swapRows_apply, Matrix.one_apply]
  have other : X * A = !![1, 1; 1, 0] := by simp [X, A]
  have low : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K).IsLowerTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have ones : ∀ i, (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) i i = 1 := by
    intro i
    fin_cases i <;> rfl
  refine ⟨isPermutation_one, ?_, fun e => ?_, ?_, one_mul _, ⟨low, ones, ?_, ?_⟩, other,
    ⟨low, ones, ?_, ?_⟩⟩
  · rw [x]
    exact (made_iff _).mpr ⟨1, .swap 0 1 (by decide) .one⟩
  · simpa [X] using congrArg (fun M => M 0 0) e
  · rw [isUnit_iff_isUnit_det]
    simp [A]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · simp [A]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · rw [other]
    simp

/-- lin.pivot.permuted-lu.proof — for every field and every `n ≥ 1`:
(a) an invertible `A` has a permutation matrix `P` with `PA = LU`;
(b) whenever `PA = LU`, the determinant of `A` is the product of the pivots up to sign, with `+` for
an even and `-` for an odd number of exchanges that make `P`;
(c) two different permutation matrices can serve for one invertible matrix of size two. -/
theorem permuted_lu (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    (∀ A : Matrix (Fin n) (Fin n) K, IsUnit A →
      (∃ P L U, IsPermutation P ∧ LU (P * A) L U) ∧
      ∀ P L U, IsPermutation P → LU (P * A) L U →
        (A.det = ∏ i, U i i ∨ A.det = -∏ i, U i i) ∧
        ∀ s, Made s P → (Even s → A.det = ∏ i, U i i) ∧ (Odd s → A.det = -∏ i, U i i)) ∧
    ∃ (A P P' : Matrix (Fin 2) (Fin 2) K), IsUnit A ∧ IsPermutation P ∧ IsPermutation P' ∧
      P ≠ P' ∧ P * A = !![1, 0; 1, 1] ∧ P' * A = !![1, 1; 1, 0] ∧
      LU (P * A) !![1, 0; 1, 1] !![1, 0; 0, 1] ∧ LU (P' * A) !![1, 0; 1, 1] !![1, 1; 0, -1] := by
  refine ⟨fun A a => ⟨factor hn A a, fun P L U p h => ?_⟩, ?_⟩
  · have sign (s : ℕ) (m : Made s P) :
        (Even s → A.det = ∏ i, U i i) ∧ (Odd s → A.det = -∏ i, U i i) := by
      have v := det_value h m
      exact ⟨fun e => by rw [v, e.neg_one_pow, one_mul],
        fun o => by rw [v, o.neg_one_pow, neg_one_mul]⟩
    obtain ⟨s, m⟩ := (made_iff P).mp p
    exact ⟨(Nat.even_or_odd s).imp (sign s m).1 (sign s m).2, sign⟩
  · obtain ⟨p, p', ne, unit, e, h, e', h'⟩ := twoOrders K
    exact ⟨_, _, _, unit, p, p', ne, e, e', h, h'⟩

end Arche.Lessons.Linear.PermutedLU
