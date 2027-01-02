import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime2.NextPrime

/-- The two requested representations, with their sign and order restrictions. -/
def Represents (p : ℕ) (x y z w : ℤ) : Prop :=
  x > y ∧ y > 0 ∧ z > 0 ∧ w > 0 ∧
  x^2 + y^2 = 2*(p : ℤ) ∧ 2*(p : ℤ) = 3*z^2 + 7*w^2

/-- The first qualifying prime after five and the unique ordered positive answer. -/
theorem certificate :
    IsLeast {p : ℕ | p.Prime ∧ 5 < p ∧ p % 4 = 1 ∧ p % 3 = 2 ∧
      (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)} 17 ∧
    Represents 17 5 3 3 1 ∧
    ∀ x y z w : ℤ, Represents 17 x y z w → x = 5 ∧ y = 3 ∧ z = 3 ∧ w = 1 := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num [Represents], ?_⟩
  · rintro p ⟨-,hp,h4,h3,-⟩
    omega
  · rintro x y z w ⟨hxy,hy,hz,hw,h,k⟩
    norm_num at h k
    have hx : x = 5 := by
      have low : 4 < x := by
        by_contra! hle
        nlinarith
      have high : x < 6 := by
        by_contra! hge
        nlinarith [sq_nonneg y]
      omega
    subst x
    have hy' : y = 3 := by nlinarith
    have hw' : w ≤ 2 := by
      by_contra! hge
      nlinarith [sq_nonneg z]
    interval_cases w
    · exact ⟨rfl,hy',by nlinarith,rfl⟩
    · nlinarith [(show 0 ≤ (z-1)*(z-2) by
        rcases le_or_gt z 1 with h1 | h1
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega))]

end Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime2.NextPrime
