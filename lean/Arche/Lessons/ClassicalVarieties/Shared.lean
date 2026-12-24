import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Lines, planes and forms in projective space

The definitions that the files of this folder share. A point of the projective space of
`Fin n → K` is the span of a nonzero vector, a line is a subspace of rank 2, a plane is a
subspace of rank 3. Forms are homogeneous elements of `MvPolynomial (Fin n) K`.
-/

noncomputable section

namespace Arche.Lessons.ClassicalVarieties.Shared

open MvPolynomial Module

variable {K : Type*} [Field K] {n : ℕ}

/-- A line of the projective space of `Fin n → K`. -/
def IsLine (L : Submodule K (Fin n → K)) : Prop := finrank K L = 2

/-- A plane of the projective space of `Fin n → K`. -/
def IsPlane (E : Submodule K (Fin n → K)) : Prop := finrank K E = 3

/-- Two subspaces have a common point in projective space. -/
def Meets (L M : Submodule K (Fin n → K)) : Prop := L ⊓ M ≠ ⊥

/-- The form `F` is zero at all points of `L`. -/
def ZeroOn (F : MvPolynomial (Fin n) K) (L : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ L, eval x F = 0

/-- The partial derivatives of `F` have no common zero except 0. -/
def Smooth (F : MvPolynomial (Fin n) K) : Prop :=
  ∀ x : Fin n → K, (∀ i, eval x (pderiv i F) = 0) → x = 0

/-- The set of the lines on the hypersurface `F = 0`. -/
def linesOn (F : MvPolynomial (Fin n) K) : Set (Submodule K (Fin n → K)) :=
  {L | IsLine L ∧ ZeroOn F L}

/-- The tangent space `∑ i, ∂ᵢF(p) xᵢ = 0` at the point of `p`. -/
def tangent (F : MvPolynomial (Fin n) K) (p : Fin n → K) : Submodule K (Fin n → K) :=
  LinearMap.ker (∑ i, eval p (pderiv i F) • (LinearMap.proj i : (Fin n → K) →ₗ[K] K))

theorem mem_tangent (F : MvPolynomial (Fin n) K) (p x : Fin n → K) :
    x ∈ tangent F p ↔ ∑ i, eval p (pderiv i F) * x i = 0 := by
  simp [tangent, LinearMap.sum_apply]

theorem mem_linesOn {F : MvPolynomial (Fin n) K} {L : Submodule K (Fin n → K)} :
    L ∈ linesOn F ↔ finrank K L = 2 ∧ ∀ x ∈ L, eval x F = 0 := Iff.rfl

end Arche.Lessons.ClassicalVarieties.Shared
