import Mathlib

open MeasureTheory Set

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Rectangle

variable {a b c d : ℝ}

/-- The four directed side integrals, starting at the bottom left. -/
noncomputable def work (a b c d : ℝ) (P Q : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x in a..b, P (x,c)) + (∫ y in c..d, Q (b,y)) +
  (∫ x in b..a, P (x,d)) + (∫ y in d..c, Q (a,y))

private theorem sides (hab : a ≤ b) (hcd : c ≤ d) (P D : ℝ × ℝ → ℝ)
    (hD : ContinuousOn D (Icc a b ×ˢ Icc c d))
    (hP : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => P (x,t)) (D (x,y)) y)
    (hX : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, DifferentiableAt ℝ (fun t => P (t,y)) x) :
    (∫ z in Icc a b ×ˢ Icc c d, D z ∂volume.prod volume) =
      (∫ x in a..b, P (x,d)) - (∫ x in a..b, P (x,c)) := by
  have he (y) (hy : y ∈ Icc c d) :
      IntervalIntegrable (fun x => P (x,y)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact fun x hx => (hX y hy x hx).continuousAt.continuousWithinAt
  rw [setIntegral_prod D (hD.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
    ← intervalIntegral.integral_sub (he d (right_mem_Icc.mpr hcd)) (he c (left_mem_Icc.mpr hcd)),
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => P (x,t))
  · rw [uIcc_of_le hcd]
    exact hP x hx
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd]
    exact hD.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hx, hy⟩)

/-- Only the cross partials need to be continuous. The other two partials
are used just to ensure that the side integrals exist. -/
theorem green (hab : a ≤ b) (hcd : c ≤ d) (P Q Py Qx : ℝ × ℝ → ℝ)
    (cp : ContinuousOn Py (Icc a b ×ˢ Icc c d))
    (cq : ContinuousOn Qx (Icc a b ×ˢ Icc c d))
    (hp : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => P (x,t)) (Py (x,y)) y)
    (hq : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, HasDerivAt (fun t => Q (t,y)) (Qx (x,y)) x)
    (px : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, DifferentiableAt ℝ (fun t => P (t,y)) x)
    (qy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, DifferentiableAt ℝ (fun t => Q (x,t)) y) :
    work a b c d P Q = ∫ z in Icc a b ×ˢ Icc c d, Qx z - Py z := by
  have cs : ContinuousOn (fun z : ℝ × ℝ => Qx z.swap) (Icc c d ×ˢ Icc a b) :=
    cq.comp continuous_swap.continuousOn (fun _ h => ⟨h.2, h.1⟩)
  have hor := sides hab hcd P Py cp hp px
  have vert := sides hcd hab (fun z => Q z.swap) _ cs hq qy
  rw [setIntegral_prod_swap] at vert
  rw [Measure.volume_eq_prod, integral_sub
    (cq.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (cp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)), hor, vert]
  unfold work
  rw [intervalIntegral.integral_symm a b, intervalIntegral.integral_symm c d]
  simp only [Prod.swap_prod_mk]
  ring

theorem examples (a b c d : ℝ) :
    work a b c d (fun _ => 0) (fun z => z.1) = (b-a)*(d-c) ∧
    work a b c d (fun z => -z.2) (fun _ => 0) = (b-a)*(d-c) ∧
    work a b c d (fun z => -z.2/2) (fun z => z.1/2) = (b-a)*(d-c) ∧
    work a b c d (fun z => -z.2) (fun z => z.1) = 2*(b-a)*(d-c) := by
  simp only [work, intervalIntegral.integral_const, smul_eq_mul]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem certificate (hab : a ≤ b) (hcd : c ≤ d) (P Q Py Qx : ℝ × ℝ → ℝ)
    (cp : ContinuousOn Py (Icc a b ×ˢ Icc c d))
    (cq : ContinuousOn Qx (Icc a b ×ˢ Icc c d))
    (hp : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => P (x,t)) (Py (x,y)) y)
    (hq : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, HasDerivAt (fun t => Q (t,y)) (Qx (x,y)) x)
    (px : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, DifferentiableAt ℝ (fun t => P (t,y)) x)
    (qy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, DifferentiableAt ℝ (fun t => Q (x,t)) y) :
    (work a b c d P Q = ∫ z in Icc a b ×ˢ Icc c d, Qx z - Py z) ∧
    work a b c d (fun _ => 0) (fun z => z.1) = (b-a)*(d-c) ∧
    work a b c d (fun z => -z.2) (fun _ => 0) = (b-a)*(d-c) ∧
    work a b c d (fun z => -z.2/2) (fun z => z.1/2) = (b-a)*(d-c) ∧
    work a b c d (fun z => -z.2) (fun z => z.1) = 2*(b-a)*(d-c) :=
  ⟨green hab hcd P Q Py Qx cp cq hp hq px qy, examples a b c d⟩

end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Rectangle
