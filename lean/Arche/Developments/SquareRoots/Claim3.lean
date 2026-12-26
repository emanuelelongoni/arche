import Arche.Lessons.Repairs.FalseNear

set_option autoImplicit false

namespace Arche.Developments.SquareRoots.Claim3

open Arche.Lessons.Repairs

/-!
Certificate for the claim `m3` of `dev.grp.sections.cocycle.square-roots`, stated in the section
"Moving the mistake". `Circle` is the group of the complex numbers of absolute value 1.
-/

/-- The claim `m3`, for every function `s` that chooses a square root of each number. -/
theorem certificate :
    -- there are such functions
    (∃ s : Circle → Circle, ∀ x, s x ^ 2 = x) ∧
    ∀ s : Circle → Circle, (∀ x, s x ^ 2 = x) →
      -- the root of -1 is `i` or `-i`, and in both cases its square is -1
      ((s (-1) : ℂ) = Complex.I ∨ (s (-1) : ℂ) = -Complex.I) ∧
      s (-1) * s (-1) = -1 ∧
      -- `s` does not respect all products: it fails for `1 · 1` or for `(-1)(-1)`
      ¬(s (1 * 1) = s 1 * s 1 ∧ s ((-1) * (-1)) = s (-1) * s (-1)) ∧
      ¬∀ x y, s (x * y) = s x * s y := by
  refine ⟨⟨FalseNear.s, FalseNear.s_sq⟩, fun s hs => ?_⟩
  have h1 : s (-1) * s (-1) = -1 := by rw [← sq, hs]
  have h2 : ¬(s (1 * 1) = s 1 * s 1 ∧ s ((-1) * (-1)) = s (-1) * s (-1)) := by
    rintro ⟨h3, h4⟩
    have h5 : s 1 = 1 := by rwa [mul_one, eq_comm, mul_eq_left] at h3
    rw [neg_mul_neg, one_mul, h5, h1] at h4
    exact Circle.neg_ne_self 1 h4.symm
  exact ⟨(FalseNear.lifts_of_minus_one _).1.1 (hs _), h1, h2, fun h => h2 ⟨h _ _, h _ _⟩⟩

end Arche.Developments.SquareRoots.Claim3
