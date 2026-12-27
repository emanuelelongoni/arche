import Arche.Lessons.Pde.Sines

open MeasureTheory Real Set Filter
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Pointwise

def mode (n : ℕ) (x : ℝ) := sin (n*π*x)
def coef (f : ℝ → ℝ) (n : ℕ) := ∫ x in (0:ℝ)..1, f x * mode n x
def Everywhere (f : ℝ → ℝ) := ∀ x ∈ Icc (0:ℝ) 1,
  HasSum (fun n : ℕ => 2 * coef f n * mode n x) (f x)

private theorem ibp (f g h : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h) (h0 : f 0 = 0) (h1 : f 1 = 0) (n : ℕ) :
    (n*π)^2 * coef f n = -coef h n := by
  let a := (n:ℝ)*π
  let C := fun x => cos (a*x)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have cs : Continuous (mode n) := by unfold mode; fun_prop
  have cc : Continuous C := by unfold C; fun_prop
  have ds (x : ℝ) : HasDerivAt (mode n) (a*C x) x := by
    simpa [mode,C,a,mul_comm] using! ((hasDerivAt_id' x).const_mul a).sin
  have dc (x : ℝ) : HasDerivAt C (-a*mode n x) x := by
    simpa [mode,C,a,mul_comm] using! ((hasDerivAt_id' x).const_mul a).cos
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u' := g) (v' := fun x => -a*mode n x)
    cf.continuousOn cc.continuousOn (fun x _ => hf x) (fun x _ => dc x)
    (cg.intervalIntegrable _ _) ((continuous_const.mul cs).intervalIntegrable _ _)
  have e' := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u' := h) (v' := fun x => a*C x)
    cg.continuousOn cs.continuousOn (fun x _ => hg x) (fun x _ => ds x)
    (hc.intervalIntegrable _ _) ((continuous_const.mul cc).intervalIntegrable _ _)
  simp only [h0,h1, zero_mul, sub_zero, zero_sub, mul_left_comm (f _) (-a),
    intervalIntegral.integral_const_mul] at e
  simp only [show mode n 0 = 0 by simp [mode], show mode n 1 = 0 by simp [mode],
    mul_zero, sub_zero, zero_sub, mul_left_comm (g _) a, intervalIntegral.integral_const_mul] at e'
  change a^2 * coef f n = _
  unfold coef
  linear_combination e' - a*e

#check intervalIntegral.norm_integral_le_of_norm_le_const
#check intervalIntegral.integral_comp_mul_left
#check Real.summable_one_div_nat_pow
#check Real.summable_one_div_nat_pow
#check Real.sin_nat_mul_pi
#check hasSum_ite_eq
#check hasSum_ite_eq'
#check IsCompact.exists_bound_of_continuousOn

