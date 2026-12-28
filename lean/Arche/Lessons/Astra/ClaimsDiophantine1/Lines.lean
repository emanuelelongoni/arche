import Mathlib
namespace Arche.Lessons.Astra.ClaimsDiophantine1.Lines
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem conic :
    (∀ x y : ℚ, x^2+x*y+y^2 = 1 ↔ (x = -1 ∧ (y = 0 ∨ y = 1)) ∨
      ∃ t : ℚ, x = (1-t^2)/(1+t+t^2) ∧ y = (2*t+t^2)/(1+t+t^2)) ∧
    Real.arccos ((3^2+5^2-7^2)/(2*3*5)) = 120 * π / 180 := by
  constructor
  · have pos (t : ℚ) : 1+t+t^2 ≠ 0 := by nlinarith [sq_nonneg (t+1/2)]
    intro x y
    constructor
    · intro h
      by_cases hx : x = -1
      · subst x
        left
        refine ⟨rfl,?_⟩
        have : y*(y-1) = 0 := by linarith
        exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp
      right
      have hn : x+1 ≠ 0 := fun e => hx (by linarith)
      refine ⟨y/(x+1),?_,?_⟩ <;> rw [eq_div_iff (pos _)] <;> field_simp
      · linear_combination (x+1)*h
      · linear_combination y*h
    · rintro (⟨rfl,rfl|rfl⟩ | ⟨t,rfl,rfl⟩)
      · norm_num
      · norm_num
      · have ht := pos t
        field_simp
        ring
  · rw [show 120*π/180 = π-π/3 by ring, ← Real.arccos_cos (by linarith [Real.pi_pos] : 0 ≤ π-π/3)
        (by linarith [Real.pi_pos]), Real.cos_pi_sub,Real.cos_pi_div_three]
    norm_num

theorem tangent :
    HasDerivAt (fun x : ℝ => Real.sqrt (x^3-2)) (27/10) 3 ∧
    ∀ x y : ℝ, (y = 5 + 27/10*(x-3) ∧ y^2 = x^3-2) ↔
      (x=3 ∧ y=5) ∨ (x=129/100 ∧ y=383/1000) := by
  constructor
  · have d := (((hasDerivAt_id' (3:ℝ)).pow 3).sub_const 2).sqrt (by norm_num)
    convert d using 1
    norm_num [show Real.sqrt 25 = 5 by norm_num]
  intro x y
  constructor
  · rintro ⟨rfl,h⟩
    have e : (x-3)^2*(x-129/100) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp e with a|a
    · have := sq_eq_zero_iff.mp a
      left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

end
end Arche.Lessons.Astra.ClaimsDiophantine1.Lines
