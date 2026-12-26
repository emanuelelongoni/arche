import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Stages

noncomputable def rk (h y : ℝ) :=
  let a := y
  let b := y + h/2 * a
  let c := y + h/2 * b
  let d := y + h * c
  y + h/6*(a + 2*b + 2*c + d)

theorem certificate :
    (∀ h y : ℝ, y + h*(y + h/2*y) = (1+h+h^2/2)*y ∧
      rk h y = (1+h+h^2/2+h^3/6+h^4/24)*y) ∧
    |(rk (1/10))^[10] 1 - Real.exp 1| < 1/470000 ∧ (1:ℝ)/470000 < 3/10^6 := by
  have formula (h y : ℝ) : rk h y = (1+h+h^2/2+h^3/6+h^4/24)*y := by
    unfold rk
    ring
  refine ⟨fun h y => ⟨by ring, formula h y⟩, ?_, by norm_num⟩
  have it (n : ℕ) (h : ℝ) : (rk h)^[n] 1 = (1+h+h^2/2+h^3/6+h^4/24)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', formula, ih, pow_succ' _ n]
  rw [it, abs_lt]
  constructor <;> linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Stages
