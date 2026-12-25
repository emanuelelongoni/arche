import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

namespace Arche.Developments.TwoSquares.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.det.sign.two-squares`, stated in the section
"Which rule for more vectors?".
-/

/-- The claim `m3`. A map that is linear in each of two arguments is written as a linear map into
the linear maps. The values may lie in any vector space `W`, for example in the field itself. -/
theorem certificate :
    (∀ (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (f : V →ₗ[K] V →ₗ[K] W),
      -- zero for equal vectors gives the change of sign
      ((∀ v, f v v = 0) → ∀ v w, f w v = -f v w) ∧
      -- the converse, if 2 is not 0
      ((2 : K) ≠ 0 → (∀ v w, f w v = -f v w) → ∀ v, f v v = 0)) ∧
    -- the field with two elements, and `f(x, y) = xy`
    (∃ f : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2, (∀ x y, f x y = x * y) ∧
      (∀ x y, f x y = -f y x) ∧ f 1 1 = 1 ∧ (1 : ZMod 2) ≠ 0) := by
  refine ⟨fun K V W _ _ _ _ _ f => ⟨fun h v w => ?_, fun h2 h v => ?_⟩,
    LinearMap.mul (ZMod 2) (ZMod 2), fun _ _ => rfl, ?_, ?_, ?_⟩
  · have h1 := h (v + w)
    simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  · have h1 : (2 : K) • f v v = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 (h v v)
    exact (smul_eq_zero.1 h1).resolve_left h2
  · simp only [LinearMap.mul_apply']
    decide
  · simp
  · decide

end Arche.Developments.TwoSquares.Claim3
