import Arche.Lessons.Astra.GeoCurvesCurves1.Shared

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Coordinates
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves1.Shared
open Arche.Lessons.EntirePaths.ResiduePaths Arche.Lessons.SecondProofs.Curves

variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

lemma squareFTC {x y u v : ℝ → ℝ} {S : Set ℝ} (le : a ≤ b) (cS : S.Countable)
    (cx : ContinuousOn x (uIcc a b)) (cy : ContinuousOn y (uIcc a b))
    (ix : IntervalIntegrable u volume a b) (iy : IntervalIntegrable v volume a b)
    (dx : ∀ t ∈ Ioo a b \ S, HasDerivAt x (u t) t)
    (dy : ∀ t ∈ Ioo a b \ S, HasDerivAt y (v t) t)
    (ex : x a = x b) (ey : y a = y b) :
    (∫ t in a..b, x t * u t + y t * v t) = 0 := by
  have ct : ContinuousOn (fun t => (x t ^ 2 + y t ^ 2) / 2) (Icc a b) := by
    rw [uIcc_of_le le] at cx cy
    exact ((cx.pow 2).add (cy.pow 2)).div_const _
  have D (t) (ht : t ∈ Ioo a b \ S) :
      HasDerivAt (fun t => (x t ^ 2 + y t ^ 2) / 2) (x t * u t + y t * v t) t := by
    convert (((dx t ht).pow 2).add ((dy t ht).pow 2)).div_const 2 using 1
    ring
  rw [integral_eq_of_hasDerivAt_off_countable_of_le _ _ le cS ct D
    ((ix.continuousOn_mul cx).add (iy.continuousOn_mul cy)), ex, ey, sub_self]

set_option maxHeartbeats 360000 in
/-- The differentials of xy and of (x²+y²)/2 have vanishing integral.
The exceptional countable set allows distinct one-sided velocities at corners. -/
theorem identities (p : Closed γ a b) :
    xdy γ a b = -ydx γ a b ∧ detInt γ a b = xdy γ a b - ydx γ a b ∧
    (along conj γ a b).re = 0 ∧ (along conj γ a b).im = detInt γ a b := by
  obtain ⟨le, i, S, V, cS, _, sub, der, _⟩ := regular p
  have iv : IntegrableOn (deriv γ) (uIoc a b) := intervalIntegrable_iff.mp i
  have ix : IntervalIntegrable (fun t => (deriv γ t).re) volume a b :=
    intervalIntegrable_iff.mpr (Integrable.re iv)
  have iy : IntervalIntegrable (fun t => (deriv γ t).im) volume a b :=
    intervalIntegrable_iff.mpr (Integrable.im iv)
  have cx : ContinuousOn (fun t => (γ t).re) (uIcc a b) := by
    rw [uIcc_of_le le]; exact p.cont.re
  have cy : ContinuousOn (fun t => (γ t).im) (uIcc a b) := by
    rw [uIcc_of_le le]; exact p.cont.im
  have dx (t) (ht : t ∈ Ioo a b \ S) :
      HasDerivAt (fun s => (γ s).re) (deriv γ t).re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t (der t (sub ht))
  have dy (t) (ht : t ∈ Ioo a b \ S) :
      HasDerivAt (fun s => (γ s).im) (deriv γ t).im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t (der t (sub ht))
  have ixy := iy.continuousOn_mul cx
  have iyx := ix.continuousOn_mul cy
  have ic : IntervalIntegrable (fun t => conj (γ t) * deriv γ t) volume a b :=
    integrable p p.cont.conj
  refine ⟨?_, intervalIntegral.integral_sub ixy iyx, ?_, ?_⟩
  · rw [eq_neg_iff_add_eq_zero, xdy, ydx, ← intervalIntegral.integral_add ixy iyx]
    have e := integral_eq_of_hasDerivAt_off_countable_of_le
      (fun t => (γ t).re * (γ t).im) _ le cS (p.cont.re.mul p.cont.im)
      (fun t ht => by
        convert (dx t ht).mul (dy t ht) using 1
        ring) (ixy.add iyx)
    rwa [p.ends, sub_self] at e
  · rw [along, ← reCLM_apply, ← reCLM.intervalIntegral_comp_comm ic]
    simp only [reCLM_apply, mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add]
    exact squareFTC le cS cx cy ix iy dx dy (congrArg re p.ends) (congrArg im p.ends)
  · rw [along, ← imCLM_apply, ← imCLM.intervalIntegral_comp_comm ic]
    simp only [detInt, imCLM_apply, mul_im, conj_re, conj_im, neg_mul, sub_eq_add_neg]
end
end Arche.Lessons.Astra.GeoCurvesCurves1.Coordinates

