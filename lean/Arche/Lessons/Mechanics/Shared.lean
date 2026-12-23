import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic

/-!
The area form of mechanics. Coordinates of the phase space `ℝ²ⁿ` are indexed by `Fin n ⊕ Fin n`:
`Sum.inl j` is the position `q_j`, `Sum.inr j` is the momentum `p_j`.
-/

open Matrix

namespace Arche.Lessons.Mechanics.Shared

/-- The index set of the coordinates `(q, p)`. -/
abbrev Ix (n : ℕ) := Fin n ⊕ Fin n

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The matrix `J` with the blocks `0, 1, -1, 0`. -/
def J (n : ℕ) (R : Type*) [CommRing R] : Matrix (Ix n) (Ix n) R := fromBlocks 0 1 (-1) 0

/-- The area form `ω(x, y) = xᵀ J y`. -/
def omega (x y : Ix n → R) : R := x ⬝ᵥ (J n R *ᵥ y)

/-- A matrix is symplectic if it preserves the area form. -/
def Symplectic (A : Matrix (Ix n) (Ix n) R) : Prop :=
  ∀ x y, omega (A *ᵥ x) (A *ᵥ y) = omega x y

/-- `ω = ∑ dq_j ∧ dp_j`: the value on two vectors is the sum of the areas in the planes. -/
lemma omega_eq (x y : Ix n → R) :
    omega x y = ∑ j, (x (.inl j) * y (.inr j) - x (.inr j) * y (.inl j)) := by
  rw [Finset.sum_sub_distrib, sub_eq_add_neg]
  simp [omega, J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec]

/-- `J` is the negative of the matrix that Mathlib calls `J`. -/
lemma J_eq_neg : J n R = -Matrix.J (Fin n) R := by
  simp [J, Matrix.J, fromBlocks_neg]

lemma J_transpose : (J n R)ᵀ = -J n R := by simp [J_eq_neg]

lemma J_mul_J : J n R * J n R = -1 := by simp [J_eq_neg, J_squared]

/-- `ω(Ax, Ay) = ω(x, y)` for all `x, y` means `AᵀJA = J`. -/
lemma symplectic_iff {A : Matrix (Ix n) (Ix n) R} : Symplectic A ↔ Aᵀ * J n R * A = J n R := by
  have key : ∀ x y, omega (A *ᵥ x) (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * J n R * A) *ᵥ y) := by
    intro x y
    rw [omega, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  constructor
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [key, omega] at this
    simpa using this
  · intro h x y
    rw [key, h, omega]

lemma omega_self (x : Ix n → R) : omega x x = 0 := by
  rw [omega_eq]
  exact Finset.sum_eq_zero fun j _ => by ring

/-- Comparison with Mathlib: the transposed matrix lies in Mathlib's symplectic group. -/
lemma symplectic_iff_transpose_mem {A : Matrix (Ix n) (Ix n) R} :
    Symplectic A ↔ Aᵀ ∈ symplecticGroup (Fin n) R := by
  rw [symplectic_iff, SymplecticGroup.mem_iff, transpose_transpose, J_eq_neg]
  simp

/-- `(det A)² = 1`, from the determinant of `AᵀJA = J`. -/
lemma Symplectic.det_mul_det {A : Matrix (Ix n) (Ix n) R} (h : Symplectic A) :
    A.det * A.det = 1 := by
  have u : IsUnit (J n R).det := by
    apply IsUnit.of_mul_eq_one ((-J n R).det)
    rw [← det_mul, mul_neg, J_mul_J, neg_neg, det_one]
  have e := congrArg det (symplectic_iff.mp h)
  rw [det_mul, det_mul, det_transpose] at e
  exact u.mul_right_cancel (by linear_combination e)

end Arche.Lessons.Mechanics.Shared
