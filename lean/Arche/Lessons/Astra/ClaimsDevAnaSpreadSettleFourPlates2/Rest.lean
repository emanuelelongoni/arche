import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates2.Rest
open Real

def Harm (u : ℝ → ℝ → ℝ) :=
  ContDiff ℝ 2 (fun z : ℝ × ℝ => u z.1 z.2) ∧
    ∀ x y, deriv (deriv (fun t => u t y)) x + deriv (deriv (u x)) y = 0

set_option maxHeartbeats 700000 in
theorem which_at_rest :
    Harm (fun x y => x^3-3*x*y^2) ∧
    ¬ Harm (fun x y => x^2+y^2) ∧
    Harm (fun x y => exp x*cos y) ∧
    Harm (fun x y => 5-x*y) := by
  refine ⟨⟨by fun_prop, ?_⟩,?_,⟨by fun_prop,?_⟩,⟨by fun_prop,?_⟩⟩
  · intro x y
    have dx (z : ℝ) : HasDerivAt (fun t => t^3-3*t*y^2) (3*z^2-3*y^2) z := by
      convert! ((hasDerivAt_id' z).pow 3).sub (((hasDerivAt_id' z).const_mul 3).mul_const (y^2)) using 1
      norm_num
    have dy (z : ℝ) : HasDerivAt (fun t => x^3-3*x*t^2) (-(3*x*(2*z))) z := by
      convert! (((hasDerivAt_id' z).pow 2).const_mul (3*x)).const_sub (x^3) using 1
      norm_num
    erw [funext fun z => (dx z).deriv, funext fun z => (dy z).deriv,
      ((((hasDerivAt_id' x).pow 2).const_mul 3).sub_const (3*y^2)).deriv,
      ((((hasDerivAt_id' y).const_mul 2).const_mul (3*x)).neg).deriv]
    norm_num
    ring
  · intro h
    have bad := h.2 0 0
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, zero_add] at bad
    have d (z : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*z) z := by
      simpa using! (hasDerivAt_id' z).pow 2
    erw [funext fun z => (d z).deriv, ((hasDerivAt_id' (0:ℝ)).const_mul 2).deriv] at bad
    norm_num at bad
  · intro x y
    dsimp only
    rw [funext fun z => ((hasDerivAt_exp z).mul_const (cos y)).deriv,
      funext fun z => ((hasDerivAt_cos z).const_mul (exp x)).deriv,
      ((hasDerivAt_exp x).mul_const (cos y)).deriv,
      (show HasDerivAt (fun z => exp x * -sin z) _ y from ((hasDerivAt_sin y).neg.const_mul (exp x))).deriv]
    ring
  · intro x y
    dsimp only
    have dx : deriv (fun t : ℝ => 5-t*y) = fun _ => -y := by
      funext t
      simpa using! (((hasDerivAt_id' t).mul_const y).const_sub 5).deriv
    have dy : deriv (fun t : ℝ => 5-x*t) = fun _ => -x := by
      funext t
      simpa using! (((hasDerivAt_id' t).const_mul x).const_sub 5).deriv
    rw [dx,dy]
    simp

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates2.Rest
