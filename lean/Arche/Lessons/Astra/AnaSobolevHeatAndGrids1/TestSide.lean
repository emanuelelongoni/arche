import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Cutoff

/-! Step 1. Using an antisymmetric test at a side. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.TestSide

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Cutoff
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {F u η : Scalar} {g : Vector} {p n : Plane}

/-- Foot of the perpendicular on the line. -/
def foot (p n x : Plane) := x - height p n x • n

lemma on_line (hn : ‖n‖ = 1) (p x : Plane) : height p n (foot p n x) = 0 := by
  unfold foot height
  rw [sub_right_comm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

lemma foot_dist (hn : ‖n‖ = 1) (p x : Plane) : ‖x - foot p n x‖ = |height p n x| := by
  simp [foot, norm_smul, hn]

lemma vanish_bound (hn : ‖n‖ = 1) (s : ContDiff ℝ ∞ η)
    (z : ∀ x, height p n x = 0 → η x = 0) {M : ℝ} (m : ∀ x, ‖fderiv ℝ η x‖ ≤ M)
    (x : Plane) : |η x| ≤ M * |height p n x| := by
  have b := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => s.differentiable (by simp) y) (fun y _ => m y)
    (mem_univ (foot p n x)) (mem_univ x)
  rwa [z _ (on_line hn p x), sub_zero, Real.norm_eq_abs, foot_dist hn] at b

lemma strip_uniform (hn : ‖n‖ = 1) (s : ContDiff ℝ ∞ η) (c : HasCompactSupport η)
    (z : ∀ x, height p n x = 0 → η x = 0) :
    ∃ B : ℝ, ∀ (k : ℕ) (x v : Plane),
      |fderiv ℝ (cut k (height p n) * η) x v| ≤ B * ‖v‖ := by
  obtain ⟨C,c0,t⟩ := θ_bound
  obtain ⟨M,m⟩ := (c.fderiv ℝ).exists_bound_of_continuous (s.continuous_fderiv (by simp))
  have m0 := (norm_nonneg _).trans (m 0)
  refine ⟨M + M*C, fun k x v => ?_⟩
  have d := height_smooth p n
  rw [fderiv_mul ((cut_smooth k d).differentiable (by simp) x)
    (s.differentiable (by simp) x)]
  change |cut k (height p n) x * fderiv ℝ η x v + η x * fderiv ℝ (cut k (height p n)) x v| ≤ _
  rw [cut_diff k d, height_diff, add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) (abs_θ k _) |>.trans ?_
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ η x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (m x) (norm_nonneg _))
  · rw [abs_mul, abs_mul, ← mul_assoc]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · apply (mul_le_mul_of_nonneg_right (vanish_bound hn s z m x) (abs_nonneg _)).trans
      rw [mul_assoc, mul_comm |height p n x|]
      exact mul_le_mul_of_nonneg_left (t k _) m0
    · simpa [hn] using abs_real_inner_le_norm v n

/-- Approximating in H¹₀ by compactly supported smooth functions lets us
integrate by parts against a test crossing the boundary. -/
lemma boundary_green (o : IsOpen U) (hu : HasGrad0 U 2 u g) (t : IsTest univ η) :
    (∫ x in U, ⟪g x, ∇ η x⟫) = - ∫ x in U, u x * lap η x := by
  have a := green (SobolevSpaces.Rellich.extend o hu) t
  rw [Measure.restrict_univ] at a
  rw [← integral_indicator o.measurableSet, ← integral_indicator o.measurableSet]
  have i : U.indicator (fun x => ⟪g x, ∇ η x⟫) = fun x => ⟪U.indicator g x, ∇ η x⟫ := by
    ext x; by_cases h : x ∈ U <;> simp [h]
  have j : U.indicator (fun x => u x * lap η x) = fun x => U.indicator u x * lap η x := by
    ext x; by_cases h : x ∈ U <;> simp [h]
  rw [i, j]
  exact a


lemma test_vanish (o : IsOpen U) (b : Bornology.IsBounded U)
    (hu : HasGrad0 U 2 u g) (e : WeakEq U F g)
    (hn : ‖n‖ = 1) (pos : ∀ x ∈ U, 0 < height p n x)
    (t : IsTest univ η) (z : ∀ x, height p n x = 0 → η x = 0)
    (front : ∀ x ∈ frontier U, x ∈ tsupport η → height p n x = 0)
    (load : ∀ x ∈ tsupport η, F x = 0) : (∫ x in U, u x * lap η x) = 0 := by
  let ψ := fun k => cut k (height p n) * η
  have sm (k) : ContDiff ℝ ∞ (ψ k) := (cut_smooth _ (height_smooth p n)).mul t.smooth
  have eq (k) : (∫ x in U, ⟪g x, ∇ (ψ k) x⟫) = 0 := by
    have test : IsTest U (U.indicator (ψ k)) :=
      strip_test o b (height_smooth _ _) t.smooth front k
    have eq := e _ _ ⟨test.hasGrad, fun _ => _, fun _ => test, by simp [SobTendsto, sobNorm]⟩
    refine (integral_congr_ae ?_).trans (eq.trans (integral_eq_zero_of_ae ?_))
    · filter_upwards [ae_restrict_mem o.measurableSet] with x hx
      rw [(indicator_inside o (ψ k) hx).gradient_eq]
    · filter_upwards [ae_restrict_mem o.measurableSet] with x hx
      rw [indicator_of_mem hx]
      by_cases h : x ∈ tsupport η
      · simp [load _ h]
      · simp [ψ, image_eq_zero_of_notMem_tsupport h]
  obtain ⟨B,hB⟩ := strip_uniform hn t.smooth t.compact z
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using b.measure_lt_top (μ := (volume : Measure Plane))⟩
  have lim : Tendsto (fun k => ∫ x in U, ⟪g x, ∇ (ψ k) x⟫)
      atTop (𝓝 (∫ x in U, ⟪g x, ∇ η x⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => B * ‖g x‖)
      (fun k => hu.grad_mem.aestronglyMeasurable.inner
        (continuous_grad ((sm k).of_le (by simp))).aestronglyMeasurable)
      ((hu.grad_mem.integrable (by norm_num)).norm.const_mul _) (fun k => ?_) ?_
    · filter_upwards with x
      rw [real_inner_comm, inner_gradient_left, Real.norm_eq_abs]
      exact hB k _ _
    · filter_upwards [ae_restrict_mem o.measurableSet] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cut_one (height_cont _ _).continuousAt (pos x hx)] with k hk
      have a : ψ k =ᶠ[𝓝 x] η := by simpa [ψ] using hk.mul (EventuallyEq.refl _ η)
      rw [a.gradient_eq]
  have z' := tendsto_nhds_unique lim (tendsto_const_nhds (x := (0 : ℝ)) |>.congr fun k => (eq k).symm)
  rw [boundary_green o hu t, neg_eq_zero] at z'
  exact z'

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.TestSide
