import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Point
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff
noncomputable section

abbrev X := EuclideanSpace ℝ (Fin 2)
def square : Set X := {x | ∀ i, x i ∈ Ioo (0:ℝ) 1}
def energy (u : X → ℝ) := ∫ x, ‖fderiv ℝ u x‖^2

private def stretch (p x : X) := (3:ℝ) • x - (2:ℝ) • p

private lemma stretch_dist (p x : X) : dist (stretch p x) p = 3 * dist x p := by
  rw [dist_eq_norm, show stretch p x - p = (3:ℝ) • (x-p) by unfold stretch; module,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<3), dist_eq_norm]

private lemma smooth (p : X) : ContDiff ℝ ∞ (stretch p) := by
  unfold stretch
  fun_prop

private lemma der (p : X) {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (x : X) :
    fderiv ℝ (u ∘ stretch p) x = (3:ℝ) • fderiv ℝ u (stretch p x) := by
  have hd : HasFDerivAt (stretch p) ((3:ℝ) • ContinuousLinearMap.id ℝ X) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (3:ℝ)).sub_const _
  rw [((hu.differentiable (by simp) _).hasFDerivAt.comp x hd).fderiv]
  ext v
  simp

private lemma preserved (p : X) {u : X → ℝ} (hu : ContDiff ℝ ∞ u) :
    energy (u ∘ stretch p) = energy u := by
  let g (x : X) := ‖fderiv ℝ u x‖^2
  have h (x : X) : ‖fderiv ℝ (u ∘ stretch p) x‖^2 =
      9 * g ((3:ℝ) • x - (2:ℝ) • p) := by
    rw [der p hu, norm_smul, mul_pow, Real.norm_eq_abs]
    norm_num [g, stretch]
  unfold energy
  simp_rw [h]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x => g (x - (2:ℝ) • p)) 3 (by norm_num),
    integral_sub_right_eq_self g, smul_eq_mul]
  change _ = ∫ x, g x
  norm_num
  <;> ring

private lemma finite {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    Integrable (fun x => ‖fderiv ℝ u x‖^2) := by
  apply ((hu.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
  exact (hs.fderiv ℝ).comp_left (g := fun D => ‖D‖^2) (by simp)

#check HasCompactSupport.fderiv
#check HasCompactSupport.comp_left
#check tsupport_subset_iff
#check ContDiffBump.contDiff
#check ContDiffBump.eventuallyEq_one_of_mem_ball
#check Filter.EventuallyEq.fderiv_eq
#check gradient
#check toDual_gradient
#check Metric.nhds_basis_closedBall
#check Real.sqrt_lt
#check fderiv_const_mul
