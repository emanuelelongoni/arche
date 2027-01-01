import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseAntiderivativesTwoAltimeters1.Roads

noncomputable section

abbrev Plane := ℝ × ℝ

def twist (p v : Plane) := -p.2 * v.1 + p.1 * v.2
def productRule (p v : Plane) := p.2 * v.1 + p.1 * v.2

/-- Integrate the rule at a + t(b-a), on velocity b-a, over the unit interval. -/
def along (rule : Plane → Plane → ℝ) (a b : Plane) : ℝ :=
  ∫ t : ℝ in (0)..1, rule (a + t • (b - a)) (b - a)

def road (rule : Plane → Plane → ℝ) (p : Plane) :=
  along rule (0,0) p + along rule p (1,1)

theorem twist_segment (a b : Plane) : along twist a b = a.1*b.2 - a.2*b.1 := by
  have h : ∀ t : ℝ, twist (a + t • (b-a)) (b-a) = a.1*b.2 - a.2*b.1 := by
    intro t
    simp [twist]
    ring
  simp [along, h]

theorem product_segment (a b : Plane) : along productRule a b = b.1*b.2 - a.1*a.2 := by
  have h : ∀ t : ℝ, productRule (a + t • (b-a)) (b-a) =
      productRule a (b-a) + (2*(b.1-a.1)*(b.2-a.2))*t := by
    intro t
    simp [productRule]
    ring
  unfold along
  simp_rw [h]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp [productRule]
  ring

theorem certificate :
    (∀ u v : ℝ, road twist (u,v) = u-v) ∧ along twist (0,0) (1,1) = 0 ∧
    (∀ u v : ℝ, road productRule (u,v) = 1) ∧ along productRule (0,0) (1,1) = 1 ∧
    ∀ p : Plane, ∃ D : Plane →L[ℝ] ℝ, HasFDerivAt (fun q : Plane => q.1*q.2) D p ∧
      ∀ v, D v = productRule p v := by
  refine ⟨by simp [road, twist_segment], by simp [twist_segment],
    by simp [road, product_segment], by simp [product_segment], fun p => ?_⟩
  refine ⟨_, (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul hasFDerivAt_snd, fun v => ?_⟩
  simp [productRule, mul_comm, add_comm]

end
end Arche.Lessons.Astra.ClaimsDevAnaLineariseAntiderivativesTwoAltimeters1.Roads
