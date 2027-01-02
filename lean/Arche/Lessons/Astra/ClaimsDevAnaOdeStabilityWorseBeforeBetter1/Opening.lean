import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Opening

def ivp (x y : ℝ → ℝ) := x 0 = 0 ∧ y 0 = 1 ∧
  ∀ t, HasDerivAt x (-x t + 10*y t) t ∧ HasDerivAt y (-y t) t

theorem certificate :
    ivp (fun t => 10*t*Real.exp (-t)) (fun t => Real.exp (-t)) ∧
    (∀ x y, ivp x y → ∀ t, x t = 10*t*Real.exp (-t) ∧ y t = Real.exp (-t)) ∧
    (∀ t : ℝ, 10*t*Real.exp (-t) ≤ 10/Real.exp 1) ∧
    10*1*Real.exp (-1) = 10/Real.exp 1 := by
  refine ⟨⟨by simp, by simp, fun t => ?_⟩, ?_, ?_, by rw [Real.exp_neg]; ring⟩
  · have h := (hasDerivAt_id' t).neg.exp
    constructor
    · convert ((hasDerivAt_id' t).const_mul (10:ℝ)).mul h using 1 <;> simp <;> ring
    · simpa using h
  · rintro x y ⟨x0,y0,h⟩ t
    have dy (s : ℝ) : HasDerivAt (fun u => y u * Real.exp u) 0 s := by
      convert (h s).2.mul (Real.hasDerivAt_exp s) using 1
      ring
    have hy (s : ℝ) : y s * Real.exp s = 1 := by
      simpa [y0] using is_const_of_deriv_eq_zero (fun u => (dy u).differentiableAt)
        (fun u => (dy u).deriv) s 0
    have dx (s : ℝ) : HasDerivAt (fun u => x u * Real.exp u - 10*u) 0 s := by
      convert ((h s).1.mul (Real.hasDerivAt_exp s)).sub ((hasDerivAt_id' s).const_mul 10) using 1
      nlinarith [hy s]
    have hx : x t * Real.exp t - 10*t = 0 := by
      simpa [x0] using is_const_of_deriv_eq_zero (fun u => (dx u).differentiableAt)
        (fun u => (dx u).deriv) t 0
    rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos t).ne']
    exact ⟨sub_eq_zero.mp hx, by rw [← one_div, eq_div_iff (Real.exp_pos t).ne']; exact hy t⟩
  · intro t
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
    have h := Real.add_one_le_exp (t-1)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Opening
