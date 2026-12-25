import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

set_option autoImplicit false

namespace Arche.Developments.TenTimes.Claim3

open Polynomial

/-!
Certificate for the claim `m3` of `dev.lin.invariant.lines.ten-times`, stated in the section "First
the numbers". The variable `t` is Mathlib's `X`.
-/

/-- Multiplication by the variable on the polynomials over a field. -/
noncomputable def mulT (K : Type*) [Field K] : Module.End K K[X] := LinearMap.mulLeft K X

/-- On the polynomials over any field, multiplication by the variable sends `f` to `t f`. It is not
surjective, for `1` is not reached, and it has no eigenvector for any number `c`. -/
theorem certificate (K : Type*) [Field K] :
    (∀ f : K[X], mulT K f = X * f) ∧
    (¬ ∃ f : K[X], mulT K f = 1) ∧
    ¬ Function.Surjective (mulT K) ∧
    ∀ (c : K) (f : K[X]), ¬ Module.End.HasEigenvector (mulT K) c f := by
  have h1 : ¬ ∃ f : K[X], mulT K f = 1 := by
    rintro ⟨f, hf⟩
    have h := congrArg (fun p : K[X] => p.coeff 0) hf
    simp [mulT] at h
  refine ⟨fun f => rfl, h1, fun h => h1 (h 1), fun c f hf => ?_⟩
  have h : (X - C c) * f = 0 := by
    have h2 : X * f = c • f := hf.apply_eq_smul
    rw [sub_mul, h2, smul_eq_C_mul, sub_self]
  exact (mul_eq_zero.1 h).elim (X_sub_C_ne_zero c) hf.2

end Arche.Developments.TenTimes.Claim3
