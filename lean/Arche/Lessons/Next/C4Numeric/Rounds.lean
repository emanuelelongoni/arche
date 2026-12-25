import Arche.Lessons.Next.C4Numeric.Iteration

/-!
The methods of Jacobi and of Gauss and Seidel (`lin.numeric.dominant`), as rounds and as
repetitions `x' = G x + c`.
-/

set_option autoImplicit false

open Matrix Finset
noncomputable section
namespace Arche.Lessons.Next.C4Numeric.Rounds

open Arche.Lessons.Next.C4Numeric.Iteration

variable {n : ℕ} {K : Type*} [Field K]

/-- One round of Jacobi's method takes `x` to `x'`: the `i`th equation is solved for the `i`th
unknown, with the old values of the others. -/
def IsJacobi (A : Matrix (Fin n) (Fin n) K) (b x x' : Fin n → K) : Prop :=
  ∀ i, x' i = (A i i)⁻¹ * (b i - ∑ j ∈ univ.erase i, A i j * x j)

/-- One round of the method of Gauss and Seidel takes `x` to `x'`: new values are used as soon as
they are there. -/
def IsSeidel (A : Matrix (Fin n) (Fin n) K) (b x x' : Fin n → K) : Prop :=
  ∀ i, x' i = (A i i)⁻¹ * (b i - ∑ j ∈ univ.filter (· < i), A i j * x' j
    - ∑ j ∈ univ.filter (i < ·), A i j * x j)

/-- The diagonal of `A`. -/
def jacobiM (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  diagonal fun i => A i i

/-- The entries `a_ij` with `j ≤ i`. -/
def seidelM (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  of fun i j => if j ≤ i then A i j else 0

/-- The matrix `G` of Jacobi's method. -/
def jacobiG (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (jacobiM A)⁻¹ * (jacobiM A - A)

/-- The matrix `G` of the method of Gauss and Seidel. -/
def seidelG (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (seidelM A)⁻¹ * (seidelM A - A)

variable {A : Matrix (Fin n) (Fin n) K} (hA : ∀ i, A i i ≠ 0)
include hA

lemma isUnit_jacobiM : IsUnit (jacobiM A) := by
  rw [isUnit_iff_isUnit_det, jacobiM, det_diagonal, isUnit_iff_ne_zero]
  exact prod_ne_zero_iff.mpr fun i _ => hA i

lemma isUnit_seidelM : IsUnit (seidelM A) := by
  have low : (seidelM A).BlockTriangular OrderDual.toDual := fun i j h => by
    have : ¬ j ≤ i := not_le.mpr h
    simp [seidelM, this]
  rw [isUnit_iff_isUnit_det, det_of_isLowerTriangular _ low, isUnit_iff_ne_zero]
  exact prod_ne_zero_iff.mpr fun i _ => by simpa [seidelM] using hA i

omit hA in
lemma sum_split (i : Fin n) (f : Fin n → K) :
    ∑ j, f j = ∑ j ∈ univ.filter (· < i), f j + f i + ∑ j ∈ univ.filter (i < ·), f j := by
  rw [← sum_filter_add_sum_filter_not univ (· < i) f, add_assoc]
  congr 1
  have : univ.filter (fun j => ¬ j < i) = insert i (univ.filter (i < ·)) := by
    ext j
    simp [le_iff_eq_or_lt, eq_comm]
  rw [this, sum_insert (by simp)]

/-- Jacobi's round is the repetition with `M` the diagonal of `A`. -/
lemma isJacobi_iff (b x x' : Fin n → K) :
    IsJacobi A b x x' ↔ x' = jacobiG A *ᵥ x + (jacobiM A)⁻¹ *ᵥ b := by
  rw [jacobiG, ← round_iff (isUnit_jacobiM hA), funext_iff]
  refine forall_congr' fun i => ?_
  have h := add_sum_erase univ (fun j => A i j * x j) (mem_univ i)
  have e : (A *ᵥ x) i = ∑ j, A i j * x j := rfl
  rw [eq_inv_mul_iff_mul_eq₀ (hA i), sub_mulVec, jacobiM]
  simp only [Pi.add_apply, Pi.sub_apply, mulVec_diagonal]
  rw [e, ← h]
  constructor <;> intro h' <;> rw [h'] <;> ring

/-- The round of Gauss and Seidel is the repetition with `M` the entries `a_ij`, `j ≤ i`. -/
lemma isSeidel_iff (b x x' : Fin n → K) :
    IsSeidel A b x x' ↔ x' = seidelG A *ᵥ x + (seidelM A)⁻¹ *ᵥ b := by
  rw [seidelG, ← round_iff (isUnit_seidelM hA), funext_iff]
  refine forall_congr' fun i => ?_
  have e : (A *ᵥ x) i = ∑ j, A i j * x j := rfl
  have m (y : Fin n → K) : (seidelM A *ᵥ y) i
      = ∑ j ∈ univ.filter (· < i), A i j * y j + A i i * y i := by
    change ∑ j, (seidelM A) i j * y j = _
    rw [sum_split i]
    have z : ∑ j ∈ univ.filter (i < ·), seidelM A i j * y j = 0 :=
      sum_eq_zero fun j hj => by
        have : ¬ j ≤ i := not_le.mpr (mem_filter.mp hj).2
        simp [seidelM, this]
    rw [z, add_zero]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have : j ≤ i := (mem_filter.mp hj).2.le
      simp [seidelM, this]
    · simp [seidelM]
  rw [eq_inv_mul_iff_mul_eq₀ (hA i), sub_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [m, m, e, sum_split i]
  constructor <;> intro h'
  · rw [h']; ring
  · linear_combination h'

/-- A point is a fixed point of a round if and only if it solves `A x = b`. -/
lemma jacobi_fixed_iff (b x : Fin n → K) : IsJacobi A b x x ↔ A *ᵥ x = b := by
  rw [isJacobi_iff hA, jacobiG, fixed_iff (isUnit_jacobiM hA), sub_sub_cancel]

lemma seidel_fixed_iff (b x : Fin n → K) : IsSeidel A b x x ↔ A *ᵥ x = b := by
  rw [isSeidel_iff hA, seidelG, fixed_iff (isUnit_seidelM hA), sub_sub_cancel]

end Arche.Lessons.Next.C4Numeric.Rounds
