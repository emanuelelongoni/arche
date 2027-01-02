import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Frames
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

/-! Dirichlet energy under a holomorphic change of variable. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Conformal

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared Frames
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000
open InnerProductSpace Complex
open scoped ComplexConjugate


section
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

lemma grad_frame (f : Y → ℝ) (a : Y) (e : X ≃ₗᵢ[ℝ] Y) (x : X) :
    e (∇ (f ∘ frame a e) x) = ∇ f (frame a e x) := by
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [e.inner_map_map, inner_gradient_left, inner_gradient_left, frame_diff]

lemma norm_grad_frame (f : Y → ℝ) (a : Y) (e : X ≃ₗᵢ[ℝ] Y) (x : X) :
    ‖∇ (f ∘ frame a e) x‖ = ‖∇ f (frame a e x)‖ :=
  (e.norm_map _).symm.trans (congrArg norm (grad_frame f a e x))

end

variable {w : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}

def γ (w : ℂ → ℝ) (z : ℂ) : ℂ := fderiv ℝ w z 1 - I * fderiv ℝ w z I

lemma along (w : ℂ → ℝ) (z v : ℂ) : fderiv ℝ w z v = (γ w z * v).re := by
  nth_rw 1 [show v = v.re • (1 : ℂ) + v.im • I by simp]
  rw [map_add, map_smul, map_smul]
  simp [γ]
  ring

lemma grad_gamma (w : ℂ → ℝ) (z : ℂ) : ∇ w z = conj (γ w z) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, along, real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  simp [mul_comm]

lemma norm_gamma (w : ℂ → ℝ) (z : ℂ) : ‖γ w z‖ = ‖∇ w z‖ := by
  rw [grad_gamma, Complex.norm_conj]

lemma real_diff (h : DifferentiableAt ℂ f z) (v : ℂ) :
    fderiv ℝ f z v = deriv f z * v := by
  rw [h.fderiv_restrictScalars (𝕜 := ℝ)]
  change fderiv ℂ f z v = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

lemma jacobian (h : DifferentiableAt ℂ f z) : (fderiv ℝ f z).det = ‖deriv f z‖ ^ 2 := by
  have E : (fderiv ℝ f z).toLinearMap = Algebra.lmul ℝ ℂ (deriv f z) :=
    LinearMap.ext (real_diff h)
  change LinearMap.det _ = _
  rw [E, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

lemma gamma_comp (h : DifferentiableAt ℝ w (f z)) (a : DifferentiableAt ℂ f z) :
    γ (w ∘ f) z = γ w (f z) * deriv f z := by
  unfold γ
  rw [fderiv_comp _ h (a.restrictScalars ℝ), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, real_diff a, real_diff a, mul_one, along, along]
  change ((γ w (f z) * deriv f z).re : ℂ) - I * (γ w (f z) * (deriv f z * I)).re =
    γ w (f z) * deriv f z
  rw [← mul_assoc]
  generalize γ w (f z) * deriv f z = v
  apply Complex.ext <;> simp

/-- Locally write the harmonic function as a real part. -/
lemma harmonic_comp (h : HarmonicAt w (f z)) (a : AnalyticAt ℂ f z) :
    HarmonicAt (w ∘ f) z := by
  obtain ⟨R, r, hr⟩ := Metric.eventually_nhds_iff.mp h.eventually
  have hf : HarmonicOnNhd w (ball (f z) R) := fun _ hx => hr hx
  obtain ⟨g, hg, he⟩ := hf.exists_analyticOnNhd_ball_re_eq
  have an := (hg _ (mem_ball_self r)).comp a
  refine (harmonicAt_congr_nhds ?_).mpr an.harmonicAt_re
  filter_upwards [a.continuousAt.eventually (ball_mem_nhds _ r)] with x hx using (he hx).symm

lemma density (h : DifferentiableAt ℝ w (f z)) (a : DifferentiableAt ℂ f z) :
    |(fderiv ℝ f z).det| • ‖∇ w (f z)‖ ^ 2 = ‖γ (w ∘ f) z‖ ^ 2 := by
  rw [gamma_comp h a, jacobian a, norm_mul, norm_gamma, abs_of_nonneg (sq_nonneg _), smul_eq_mul]
  ring

lemma energy_change {S : Set ℂ} (s : MeasurableSet S) (i : InjOn f S)
    (a : ∀ z ∈ S, DifferentiableAt ℂ f z) (h : ∀ z ∈ S, DifferentiableAt ℝ w (f z))
    (e : IntegrableOn (fun z => ‖∇ w z‖ ^ 2) (f '' S)) :
    IntegrableOn (fun z => ‖γ (w ∘ f) z‖ ^ 2) S ∧
    (∫ z in S, ‖γ (w ∘ f) z‖ ^ 2) = ∫ z in f '' S, ‖∇ w z‖ ^ 2 := by
  have d : ∀ z ∈ S, HasFDerivWithinAt f (fderiv ℝ f z) S z :=
    fun z hz => ((a z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have eq : (fun z => |(fderiv ℝ f z).det| • ‖∇ w (f z)‖ ^ 2) =ᵐ[volume.restrict S]
      (fun z => ‖γ (w ∘ f) z‖ ^ 2) :=
    (ae_restrict_mem s).mono fun z hz => density (h z hz) (a z hz)
  exact ⟨((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume s d i _).mp e).congr eq,
    (integral_congr_ae eq.symm).trans
      (integral_image_eq_integral_abs_det_fderiv_smul volume s d i (fun z => ‖∇ w z‖ ^ 2)).symm⟩

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Conformal
