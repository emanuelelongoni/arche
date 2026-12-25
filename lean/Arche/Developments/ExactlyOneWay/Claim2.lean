import Arche.Developments.ExactlyOneWay.Claim8
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option autoImplicit false

namespace Arche.Developments.ExactlyOneWay.Claim2

/-!
Certificate for the claim `m2` of `dev.mod.free.basis.exactly-one-way`, stated in the examples of the section "Exactly one way".
A family is a basis if it is linearly independent and spans the whole module.
-/

open Submodule Polynomial

/-- The Gaussian integer `i`. -/
def i : GaussianInt := ⟨0, 1⟩

/-- `p · 1 + q · i` has the parts `p` and `q`. -/
theorem combination (p q : ℤ) : p • (1 : GaussianInt) + q • i = ⟨p, q⟩ := by
  rw [zsmul_eq_mul, zsmul_eq_mul]
  ext <;> simp [i]

/-- The claim `m2`. -/
theorem certificate :
    -- `i² = -1`, and `1, i` is a basis of `ℤ[i]` over `ℤ`
    (i * i = -1 ∧ LinearIndependent ℤ ![(1 : GaussianInt), i] ∧
      span ℤ (Set.range ![(1 : GaussianInt), i]) = ⊤) ∧
    -- the powers of `X` are a basis of the left `R`-module `R[X]`, for every ring `R`
    (∀ (R : Type*) [Ring R], LinearIndependent R (fun n : ℕ => (X ^ n : R[X])) ∧
      span R (Set.range fun n : ℕ => (X ^ n : R[X])) = ⊤) ∧
    -- `(1, 1), (0, 1)` is a basis of `ℤ²`
    (LinearIndependent ℤ ![((1, 1) : ℤ × ℤ), (0, 1)] ∧
      span ℤ (Set.range ![((1, 1) : ℤ × ℤ), (0, 1)]) = ⊤) ∧
    -- `(1, 1), (-1, 1)` is independent and does not generate `ℤ²`
    LinearIndependent ℤ ![((1, 1) : ℤ × ℤ), (-1, 1)] ∧
      span ℤ (Set.range ![((1, 1) : ℤ × ℤ), (-1, 1)]) ≠ ⊤ := by
  refine ⟨⟨by decide, LinearIndependent.pair_iff.2 fun p q h => ?_, eq_top_iff'.2 fun z => ?_⟩,
    fun R _ => ?_, (Claim8.certificate 1 0 1 1).1.2 (by decide), Claim8.independent (by decide),
    fun h => absurd (Claim8.unit_of_generates h) (by decide)⟩
  · rw [combination] at h
    exact ⟨congrArg Zsqrtd.re h, congrArg Zsqrtd.im h⟩
  · rw [Matrix.range_cons_cons_empty]
    exact mem_span_pair.2 ⟨z.re, z.im, combination _ _⟩
  · have e : (fun n : ℕ => (X ^ n : R[X])) = basisMonomials R := by
      rw [coe_basisMonomials]
      exact funext fun n => (monomial_one_right_eq_X_pow n).symm
    rw [e]
    exact ⟨(basisMonomials R).linearIndependent, (basisMonomials R).span_eq⟩

end Arche.Developments.ExactlyOneWay.Claim2
