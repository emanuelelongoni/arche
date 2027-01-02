import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Frames
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Rigid reflection in an arbitrary supporting line. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Mirror

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared Frames
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


open scoped InnerProductSpace

def reflect (n : Plane) : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ n)ᗮ.reflection
def mirror (p n : Plane) := frame (p - reflect n p) (reflect n)

variable {p n a x : Plane} {r : ℝ} {f g : Scalar}

lemma mirror_formula (hn : ‖n‖ = 1) (p x : Plane) :
    mirror p n x = x - (2 * height p n x) • n := by
  have t : mirror p n x = p + reflect n (x - p) := by
    rw [mirror, frame, map_sub]; abel
  rw [t, reflect, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, hn, RCLike.ofReal_one, one_pow, div_one,
    real_inner_comm (x - p) n, height, mul_smul]
  simp only [two_smul]
  abel

lemma mirror_height (hn : ‖n‖ = 1) (p x : Plane) :
    height p n (mirror p n x) = -height p n x := by
  rw [mirror_formula hn]
  unfold height
  rw [sub_right_comm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

lemma mirror_fixed (hn : ‖n‖ = 1) (h : height p n x = 0) : mirror p n x = x := by
  simp [mirror_formula hn, h]

lemma mirror_twice (hn : ‖n‖ = 1) (p x : Plane) : mirror p n (mirror p n x) = x := by
  rw [mirror_formula hn, mirror_height hn, mirror_formula hn, mul_neg, neg_smul]
  abel

lemma mirror_ball (hn : ‖n‖ = 1) (h : height p n a = 0) :
    mirror p n x ∈ ball a r ↔ x ∈ ball a r := by
  have d : dist (mirror p n x) a = dist x a := by
    simpa only [mirror_fixed hn h] using
      (show dist (mirror p n x) (mirror p n a) = dist x a from frame_dist _ _ x a)
  simp only [mem_ball, d]

lemma mirror_pres (p n : Plane) : MeasurePreserving (mirror p n) volume volume :=
  frame_measure _ _

lemma mirror_embed (hn : ‖n‖ = 1) (p : Plane) : MeasurableEmbedding (mirror p n) :=
  let e : Plane ≃ᵐ Plane :=
    { toFun := mirror p n
      invFun := mirror p n
      left_inv := mirror_twice hn p
      right_inv := mirror_twice hn p
      measurable_toFun := (mirror_pres p n).measurable
      measurable_invFun := (mirror_pres p n).measurable }
  e.measurableEmbedding

lemma mirror_test (hn : ‖n‖ = 1) (h : height p n a = 0) (t : IsTest (ball a r) f) :
    IsTest (ball a r) (f ∘ mirror p n) := by
  have c : ContDiff ℝ ∞ (mirror p n) := frame_smooth _ _
  have sub : tsupport (f ∘ mirror p n) ⊆ ball a r :=
    fun x hx => (mirror_ball hn h).mp (t.supp (tsupport_comp_subset_preimage f c.continuous hx))
  exact ⟨t.smooth.comp c, (isCompact_closedBall a r).of_isClosed_subset (isClosed_tsupport _)
    (sub.trans ball_subset_closedBall), sub⟩

lemma partial_sub (s : ContDiff ℝ ∞ f) (t : ContDiff ℝ ∞ g) (i : Fin 2) :
    partial' i (f - g) = partial' i f - partial' i g := by
  ext x
  rw [partial', fderiv_sub (s.differentiable (by simp) x) (t.differentiable (by simp) x)]
  rfl

lemma lap_sub (s : ContDiff ℝ ∞ f) (t : ContDiff ℝ ∞ g) :
    lap (f - g) = lap f - lap g := by
  ext x
  simp only [lap, Pi.sub_apply, partial_sub s t, partial_sub (contDiff_partial s _)
    (contDiff_partial t _), Finset.sum_sub_distrib]

lemma lap_test {V : Set Plane} (t : IsTest V f) : IsTest V (lap f) := by
  have a := (t.pderiv 0).pderiv 0
  have b := (t.pderiv 1).pderiv 1
  have q := (SobolevSpaces.Shared.IsTest.add_smul a b 1).1
  rw [one_smul] at q
  rw [show lap f = partial' 0 (partial' 0 f) + partial' 1 (partial' 1 f) by
    ext x; simp [lap, Fin.sum_univ_two]]
  exact q

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Mirror
