import Mathlib
import Arche.Lessons.Curves.Fenchel

open Real Set MeasureTheory
namespace Arche.Lessons.Curves.BoundedCurvature

abbrev Space := EuclideanSpace ℝ (Fin 3)

-- A closed C² parametrization, including agreement of accelerations
-- at the seam. The derivatives here are of the periodic extension.
def Eligible (L : ℝ) : Prop :=
  0 < L ∧ ∃ γ T A : ℝ → Space,
    (∀ t ∈ Icc 0 L, HasDerivAt γ (T t) t) ∧
    (∀ t ∈ Icc 0 L, HasDerivAt T (A t) t) ∧
    ContinuousOn A (Icc 0 L) ∧
    (∀ t ∈ Icc 0 L, ‖T t‖ = 1) ∧
    (∀ t ∈ Icc 0 L, ‖A t‖ ≤ 1) ∧
    γ 0 = γ L ∧ T 0 = T L ∧ A 0 = A L

lemma lower {L : ℝ} (h : Eligible L) : 2 * π ≤ L := by
  obtain ⟨hl,γ,T,A,dg,dt,ca,u,b,g,t,_⟩ := h
  have cg : ContinuousOn γ (Icc 0 L) :=
    fun x hx => (dg x hx).continuousAt.continuousWithinAt
  have ct : ContinuousOn T (Icc 0 L) :=
    fun x hx => (dt x hx).continuousAt.continuousWithinAt
  have step := Fenchel.fenchel hl cg ct ca
    (fun x hx => dg x (Ioo_subset_Icc_self hx))
    (fun x hx => dt x (Ioo_subset_Icc_self hx)) u g t
  have upper := intervalIntegral.integral_mono_on hl.le
    (ca.norm.intervalIntegrable_of_Icc (μ := volume) hl.le)
    (intervalIntegrable_const (c := (1:ℝ))) b
  simpa using step.trans upper

def xAxis : Space := !₂[1, 0, 0]
def yAxis : Space := !₂[0, 1, 0]

noncomputable def circle (t : ℝ) := cos t • xAxis + sin t • yAxis
noncomputable def velocity (t : ℝ) := -sin t • xAxis + cos t • yAxis

lemma radius (t : ℝ) : ‖circle t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [circle, xAxis, yAxis, Fin.sum_univ_succ, cos_sq_add_sin_sq]

lemma speed (t : ℝ) : ‖velocity t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [velocity, xAxis, yAxis, Fin.sum_univ_succ, sin_sq_add_cos_sq]

lemma attains : Eligible (2 * π) := by
  refine ⟨by positivity, circle, velocity, fun t => -circle t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact ((hasDerivAt_cos t).smul_const xAxis).add ((hasDerivAt_sin t).smul_const yAxis)
  · intro t _
    unfold velocity circle
    simpa only [neg_add, neg_smul, Pi.add_def, Pi.neg_def] using
      ((hasDerivAt_sin t).neg.smul_const xAxis).add ((hasDerivAt_cos t).smul_const yAxis)
  · unfold circle
    fun_prop
  · exact fun t _ => speed t
  · intro t _
    simp [radius]
  · simp [circle]
  · simp [velocity]
  · simp [circle]

/-- x.geo.curves.bounded-curvature.solution. The unit circle realizes the
lower bound obtained by integrating the pointwise curvature bound. -/
theorem shortest : IsLeast {L | Eligible L} (2 * π) :=
  ⟨attains, fun _ h => lower h⟩

end Arche.Lessons.Curves.BoundedCurvature
