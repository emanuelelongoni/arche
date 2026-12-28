import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsContraction1.Newton
noncomputable section

open Real

def f (x : ℝ) := x^2 + 1
def step (x : ℝ) := x - f x / deriv f x

theorem double_angle :
    (∀ x ≠ 0, deriv f x ≠ 0 ∧ step x = 1/2 * (x - 1/x)) ∧
    ∀ θ, sin θ ≠ 0 → cot θ ≠ 0 →
      sin (2*θ) ≠ 0 ∧ step (cot θ) = cot (2*θ) := by
  have formula (x : ℝ) (hx : x ≠ 0) :
      deriv f x ≠ 0 ∧ step x = 1/2 * (x - 1/x) := by
    have d : HasDerivAt f (2*x) x := by
      change HasDerivAt (fun z : ℝ => z^2 + 1) (2*x) x
      simp only [hasDerivAt_add_const_iff]
      simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
    unfold step
    rw [d.deriv]
    refine ⟨by positivity, ?_⟩
    unfold f
    field_simp
    ring
  refine ⟨formula, fun θ hs hc => ?_⟩
  have h : cos θ ≠ 0 := by
    intro e
    simp [cot_eq_cos_div_sin,e] at hc
  rw [(formula _ hc).2,cot_eq_cos_div_sin,cot_eq_cos_div_sin,sin_two_mul,cos_two_mul']
  constructor
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hs) h
  · field_simp

end
end Arche.Lessons.Astra.ClaimsContraction1.Newton
