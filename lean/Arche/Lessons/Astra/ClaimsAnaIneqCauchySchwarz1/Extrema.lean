import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz1.Extrema
noncomputable section

theorem sphere :
    IsGreatest {v : ℝ | ∃ x y z : ℝ, x^2+y^2+z^2 = 1 ∧ v = x+4*y+8*z} 9 ∧
    (1/9:ℝ)^2+(4/9:ℝ)^2+(8/9:ℝ)^2 = 1 ∧ (1/9:ℝ)+4*(4/9)+8*(8/9) = 9 := by
  refine ⟨⟨⟨1/9,4/9,8/9,by norm_num⟩,?_⟩,by norm_num⟩
  rintro _ ⟨x,y,z,h,rfl⟩
  nlinarith [sq_nonneg (9*x-1),sq_nonneg (9*y-4),sq_nonneg (9*z-8)]

theorem least :
    IsLeast {v : ℝ | ∃ a b c d : ℝ, a+b+c+d = 10 ∧ v = a^2+b^2+c^2+d^2} 25 ∧
    (∀ a b c d : ℝ, a+b+c+d = 10 →
      (a^2+b^2+c^2+d^2 = 25 ↔ a = 5/2 ∧ b = 5/2 ∧ c = 5/2 ∧ d = 5/2)) := by
  have gaps (a b c d : ℝ) (h : a+b+c+d = 10) :
      a^2+b^2+c^2+d^2 = 25+(a-5/2)^2+(b-5/2)^2+(c-5/2)^2+(d-5/2)^2 := by
    linear_combination 5*h
  refine ⟨⟨⟨5/2,5/2,5/2,5/2,by norm_num⟩,?_⟩,?_⟩
  · rintro _ ⟨a,b,c,d,h,rfl⟩
    rw [gaps _ _ _ _ h]
    nlinarith [sq_nonneg (a-5/2),sq_nonneg (b-5/2),sq_nonneg (c-5/2),sq_nonneg (d-5/2)]
  intro a b c d h
  constructor
  · intro eq
    have e := gaps a b c d h
    have ha := sq_nonneg (a-5/2)
    have hb := sq_nonneg (b-5/2)
    have hc := sq_nonneg (c-5/2)
    have hd := sq_nonneg (d-5/2)
    refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> linarith
  rintro ⟨rfl,rfl,rfl,rfl⟩
  norm_num

end
end Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz1.Extrema
