import Arche.Lessons.Astra.GeoCurvesCurves3.Zones
import Arche.Lessons.Astra.GeoCurvesCurves3.Slices
import Arche.Lessons.Astra.GeoCurvesCurves3.Direction
import Arche.Lessons.Astra.GeoCurvesCurves3.Integrals

/-! x.geo.curves.star.solution. The area is the ordinary Lebesgue measure of the bounded component. At a regular parameter both the left and the right test points are located. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoCurvesCurves3.Star

open Set Metric Filter Topology
open scoped unitInterval
open Real Function MeasureTheory Bornology Arche.Lessons.SecondProofs.Curves Shared Direction Integrals
open scoped Classical
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

lemma result (F G : Axis) {c : PathFn} (e : c = path F G) (s : ContDiff ℝ 1 c)
    {d : ℝ → ℝ} (dy : ∀ t, HasDerivAt (fun t => G.e (sin t)) (d t) t)
    (cd : Continuous d) (p : Periodic (fun t => F.e (cos t) * d t) π)
    (v : ∀ t, (deriv c t).im = d t)
    (k : ∀ t, Turns (c t) (deriv c t)) {a : ℝ}
    (i : (∫ t in (0:ℝ)..2*π, F.e (cos t) * d t) = a) (pos : 0 < a) : Answer c a := by
  subst c
  obtain ⟨eq,b,u⟩ := Zones.sides F G
  refine ⟨⟨s,closed F G,inj F G⟩,?_,pos,inner F G,outer F G,eq,b,u,?_,?_,?_,left F G k⟩
  · unfold Shared.integral
    simp_rw [v]
    exact i
  · rw [eq]; exact .inl rfl
  · rw [eq]; exact .inr rfl
  · rw [Slices.area F G dy cd p,i]

lemma turnsStar (t : ℝ) : Turns (starPath t) (deriv starPath t) := by
  rw [dstar]
  change ((3*sin t^2*cos t = 0 ∨ 0 < cos t^3 * (3*sin t^2*cos t)) ∧
    (-(3*cos t^2 * -sin t) = 0 ∨ 0 < sin t^3 * -(3*cos t^2 * -sin t)))
  by_cases a : cos t = 0
  · simp [a]
  by_cases b : sin t = 0
  · simp [b]
  constructor
  · right
    rw [show cos t^3 * (3*sin t^2*cos t) = 3*sin t^2*cos t^4 by ring]
    positivity
  · right
    rw [show sin t^3 * -(3*cos t^2 * -sin t) = 3*cos t^2*sin t^4 by ring]
    positivity

lemma turnsEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    Turns (ellipse a b t) (deriv (ellipse a b) t) := by
  rw [dellipse]
  change (b*cos t = 0 ∨ 0 < a*cos t * (b*cos t)) ∧
    (-(a * -sin t) = 0 ∨ 0 < b*sin t * -(a * -sin t))
  constructor
  · by_cases c : cos t = 0
    · simp [c]
    right
    rw [show a*cos t * (b*cos t) = a*b*cos t^2 by ring]
    positivity
  · by_cases c : sin t = 0
    · simp [c]
    right
    rw [show b*sin t * -(a * -sin t) = a*b*sin t^2 by ring]
    positivity

theorem certificate (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Answer starPath (3*π/8) ∧ (∀ t, deriv starPath t = 0 ↔ cos t = 0 ∨ sin t = 0) ∧
    Answer (ellipse a b) (π*a*b) := by
  refine ⟨?_,tips,?_⟩
  · let d := fun t => 3 * sin t ^ 2 * cos t
    have q (t) : HasDerivAt (fun t => sin t^3) (d t) t := by
      simpa only [Nat.cast_ofNat,Nat.reduceSub] using! (hasDerivAt_sin t).pow 3
    have p : Periodic (fun t => cos t ^ 3 * d t) π := by
      intro t
      simp only [d,cos_add_pi,sin_add_pi]
      ring
    exact result (c := starPath) Axis.cube Axis.cube rfl (smooth (contDiff_cos.pow 3) (contDiff_sin.pow 3)) q
      (by unfold d; fun_prop) p (fun t => by rw [dstar]) turnsStar astroid (by positivity)
  · have p : Periodic (fun t => a * cos t * (b * cos t)) π := by
      intro t
      simp only [cos_add_pi]
      ring
    exact result (c := ellipse a b) (Axis.scale a ha) (Axis.scale b hb) rfl
      (smooth (contDiff_const.mul contDiff_cos) (contDiff_const.mul contDiff_sin))
      (fun t => (hasDerivAt_sin t).const_mul b) (by fun_prop) p
      (fun t => by rw [dellipse]) (turnsEllipse ha hb) (oval a b) (by positivity)

end Arche.Lessons.Astra.GeoCurvesCurves3.Star
