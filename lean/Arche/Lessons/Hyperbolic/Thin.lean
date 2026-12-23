import Mathlib
import Arche.Lessons.Hyperbolic.AreaTriangle
import Arche.Lessons.Hyperbolic.Circles

noncomputable section
namespace Arche.Lessons.Hyperbolic.Thin
open Real UpperHalfPlane MeasureTheory Set
open Arche.Lessons.Hyperbolic.HalfPlane Arche.Lessons.Hyperbolic.Triangles

/-- The area of a triangle is at most `π`, because the angles are not negative. -/
lemma triangle_bound {P Q R : Corner} (h : ¬ Collinear P Q R) :
    volume (tri P Q R) ≤ ENNReal.ofReal π := by
  have nonneg (P Q R : Corner) : 0 ≤ angle P Q R := by
    cases P <;> first | exact le_rfl | exact InnerProductGeometry.angle_nonneg _ _
  rw [(AreaTriangle.area.2.2.2.1 P Q R h).1]
  apply ENNReal.ofReal_le_ofReal
  linarith [nonneg P Q R,nonneg Q R P,nonneg R P Q]

/-- The distance of `HalfPlane`, by lengths of curves, is the metric of Mathlib. -/
lemma distance_eq (z w : ℍ) : distance z w = dist z w := by
  obtain ⟨_,a,b⟩ := Geodesics.formula z w
  apply cosh_strictMonoOn.injOn a dist_nonneg
  rw [b,UpperHalfPlane.cosh_dist,Geodesics.rhs,Complex.dist_eq]

/-- x.geo.hyperbolic.thin.solution. The disc lies in a triangle with any three corners, in `ℍ`
or ideal, that are not on one line. -/
theorem thin {P Q R : Corner} (h : ¬ Collinear P Q R) (z₀ : ℍ) {r : ℝ} (hr : 0 ≤ r)
    (sub : {z | distance z z₀ ≤ r} ⊆ tri P Q R) : cosh r ≤ 3/2 := by
  have ball : {z | distance z z₀ ≤ r} = Metric.closedBall z₀ r := by
    ext z; simp only [distance_eq,mem_ofPred_eq,Metric.mem_closedBall]
  rw [ball] at sub
  have cmp := (measure_mono sub).trans (triangle_bound h)
  rw [Circles.disc z₀ hr] at cmp
  have area := (ENNReal.ofReal_le_ofReal_iff pi_pos.le).mp cmp
  have unit : 2*(cosh r-1) ≤ 1 := by
    apply le_of_mul_le_mul_left _ pi_pos
    linarith
  linarith

end Arche.Lessons.Hyperbolic.Thin
