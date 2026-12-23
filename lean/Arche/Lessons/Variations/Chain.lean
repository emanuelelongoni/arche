import Mathlib
open Set Filter MeasureTheory intervalIntegral Real
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.Chain

/-- ana.variations.chain.proof, step 1. Sharp directional bound for each link. -/
theorem link {l t x y : ℝ} (hl : 0 < l) (unit : x^2+y^2=1) :
    l*x+t*y ≤ √(l^2+t^2) ∧
    (l*x+t*y = √(l^2+t^2) ↔ x = l/√(l^2+t^2) ∧ y = t/√(l^2+t^2)) := by
  let r := √(l^2+t^2)
  have hr : 0 < r := by unfold r; positivity
  have sq : r^2 = l^2+t^2 := sq_sqrt (by positivity)
  have gap : (r*x-l)^2+(r*y-t)^2 = 2*r*(r-(l*x+t*y)) := by
    linear_combination r^2 * unit - sq
  constructor
  · apply le_of_sub_nonneg
    exact nonneg_of_mul_nonneg_right (gap ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
      : 0 ≤ 2*r*(r-(l*x+t*y))) (by positivity)
  rw [eq_div_iff hr.ne', eq_div_iff hr.ne']
  constructor
  · intro e
    change l*x+t*y = r at e
    constructor <;> nlinarith [sq_nonneg (r*x-l),sq_nonneg (r*y-t)]
  · rintro ⟨a,b⟩
    apply mul_right_cancel₀ hr.ne'
    change (l*x+t*y)*r = r*r
    linear_combination l*a + t*b - sq

/-- ana.variations.chain.proof, step 3. Endpoint differences and elimination. -/
theorem endpoints (l c d : ℝ) :
    let L := l*(sinh (c+d)-sinh (c-d))
    let h := l*(cosh (c+d)-cosh (c-d))
    L = 2*l*sinh d*cosh c ∧ h = 2*l*sinh d*sinh c ∧ L^2-h^2=(2*l*sinh d)^2 := by
  dsimp
  rw [sinh_add,sinh_sub,cosh_add,cosh_sub]
  refine ⟨by ring,by ring,?_⟩
  linear_combination (2*l*sinh d)^2 * cosh_sq_sub_sinh_sq c
end Arche.Lessons.Variations.Chain
