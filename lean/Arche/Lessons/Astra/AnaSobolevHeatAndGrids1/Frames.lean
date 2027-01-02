import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.ClassicalSolution
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The Laplacian and the Dirichlet integral in rigid coordinates. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Frames

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


open Laplacian InnerProductSpace

section
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def frame (a : Y) (e : X ≃ₗᵢ[ℝ] Y) (z : X) := a + e z

lemma frame_smooth (a : Y) (e : X ≃ₗᵢ[ℝ] Y) : ContDiff ℝ ∞ (frame a e) :=
  contDiff_const.add e.toContinuousLinearEquiv.contDiff

lemma frame_dist (a : Y) (e : X ≃ₗᵢ[ℝ] Y) (x y : X) :
    dist (frame a e x) (frame a e y) = dist x y := by
  rw [frame, frame, dist_add_left, e.isometry.dist_eq]

lemma frame_measure [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (a : Y) (e : X ≃ₗᵢ[ℝ] Y) : MeasurePreserving (frame a e) volume volume :=
  (measurePreserving_add_left volume a).comp e.measurePreserving

/-- Differentiation commutes with a rigid change of frame, also for the
totalized derivative, since the change of frame is invertible. -/
lemma frame_diff {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Y → Z) (a : Y) (e : X ≃ₗᵢ[ℝ] Y) (x v : X) :
    fderiv ℝ (f ∘ frame a e) x v = fderiv ℝ f (frame a e x) (e v) := by
  change fderiv ℝ ((fun y => f (a + y)) ∘ e.toContinuousLinearEquiv) x v = _
  rw [e.toContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_left]
  rfl

lemma second {f : X → ℝ} {x : X} (s : ContDiffAt ℝ 2 f x) (v w : X) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [fderiv_clm_apply ((s.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (differentiableAt_const w)]
  simp

lemma second_frame {f : Y → ℝ} (a : Y) (e : X ≃ₗᵢ[ℝ] Y) {x : X}
    (s : ContDiffAt ℝ 2 f (frame a e x)) (v w : X) :
    fderiv ℝ (fderiv ℝ (f ∘ frame a e)) x v w =
      fderiv ℝ (fderiv ℝ f) (frame a e x) (e v) (e w) := by
  rw [← second (s.comp x ((frame_smooth a e).of_le (by simp)).contDiffAt), ← second s]
  simp only [frame_diff]
  exact frame_diff (fun y => fderiv ℝ f y (e w)) a e x v

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

lemma lap_basis (f : X → ℝ) (x : X) (b : OrthonormalBasis (Fin 2) ℝ X) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis f b, iteratedFDeriv_two_apply]

lemma frame_lap (b : OrthonormalBasis (Fin 2) ℝ X) {f : Y → ℝ} (a : Y)
    (e : X ≃ₗᵢ[ℝ] Y) {x : X} (s : ContDiffAt ℝ 2 f (frame a e x)) :
    Δ (f ∘ frame a e) x = Δ f (frame a e x) := by
  rw [lap_basis _ _ b, lap_basis f _ (b.map e)]
  exact Finset.sum_congr rfl fun i _ => second_frame a e s _ _

lemma frame_harm (b : OrthonormalBasis (Fin 2) ℝ X) {f : Y → ℝ} (a : Y)
    (e : X ≃ₗᵢ[ℝ] Y) {x : X} (s : HarmonicAt f (frame a e x)) :
    HarmonicAt (f ∘ frame a e) x := by
  refine ⟨s.1.comp x ((frame_smooth a e).of_le (by simp)).contDiffAt, ?_⟩
  have t := (frame_smooth a e).continuous.continuousAt (x := x)
  filter_upwards [t.eventually s.eventually, t.eventually s.2] with z hz h
  exact (frame_lap b a e hz.1).trans h

end

abbrev axes := EuclideanSpace.basisFun (Fin 2) ℝ

lemma partial_two {f : Scalar} {x : Plane} (s : ContDiffAt ℝ 2 f x) (i j : Fin 2) :
    partial' i (partial' j f) x = fderiv ℝ (fderiv ℝ f) x (unit i) (unit j) :=
  second s _ _

lemma lap_eq {f : Scalar} {x : Plane} (s : ContDiffAt ℝ 2 f x) : lap f x = Δ f x := by
  rw [lap, lap_basis _ _ axes]
  apply Finset.sum_congr rfl
  intro i _
  rw [partial_two s]
  simp only [axes, EuclideanSpace.basisFun_apply]

lemma lap_frame {f : Scalar} (s : ContDiff ℝ ∞ f) (a : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) :
    lap (f ∘ frame a e) = lap f ∘ frame a e := by
  ext x
  have s' : ContDiff ℝ 2 f := s.of_le (by simp)
  rw [lap_eq (s'.comp ((frame_smooth a e).of_le (by simp))).contDiffAt,
    frame_lap axes _ _ s'.contDiffAt, Function.comp_apply, lap_eq s'.contDiffAt]

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Frames
