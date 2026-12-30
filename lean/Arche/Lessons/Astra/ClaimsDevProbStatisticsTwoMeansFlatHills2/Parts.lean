import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared

/-! Integration by parts in the unknown mean, with the observation and the rule value fixed. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Parts

open MeasureTheory hiding pdf
open ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared
variable {d : ℕ}

lemma pdf_diff (x : V d) : ContDiff ℝ 1 (fun t => pdf t x) := by
  exact contDiff_const.mul (contDiff_const.mul
    ((contDiff_const.sub contDiff_id).norm_sq (𝕜 := ℝ))).exp

lemma derivative (x t v : V d) :
    fderiv ℝ (fun y => pdf y x) t v = pdf t x * ⟪x - t, v⟫ := by
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) t).const_sub x).norm_sq.const_smul
      (-(1/2 : ℝ))).exp.const_smul ((Real.sqrt (2 * Real.pi))⁻¹ ^ d))
  change HasFDerivAt (fun y => pdf y x) _ t at h
  rw [h.fderiv]
  simp [pdf, inner_sub_left]
  ring

lemma grad_norm (u : V d → ℝ) (t : V d) : ‖gradient u t‖ = ‖fderiv ℝ u t‖ := by
  rw [← toDual_gradient]
  exact ((InnerProductSpace.toDual ℝ _).norm_map _).symm

lemma bound (u : V d → ℝ) (hu : ContDiff ℝ 1 u) (x v t : V d) :
    pdf t x * (u t ^ 2 * ‖x - t‖ ^ 2) +
      2 * (fderiv ℝ (fun y => u y ^ 2) t v * pdf t x +
        u t ^ 2 * fderiv ℝ (fun y => pdf y x) t v) ≤
    pdf t x * (u t ^ 2 * ‖x + v - t‖ ^ 2) + pdf t x * (4 * ‖fderiv ℝ u t‖ ^ 2) := by
  have h := mul_nonneg (pdf_pos t x).le (sq_nonneg ‖(2:ℝ) • gradient u t - u t • v‖)
  rw [derivative, ((hu.differentiable one_ne_zero t).hasFDerivAt.pow 2).fderiv,
    show x + v - t = x - t + v by abel, norm_add_sq_real]
  rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    inner_gradient_left, grad_norm] at h
  norm_num
  linarith

def weighted (u : V d → ℝ) (x a t : V d) := pdf t x * (u t ^ 2 * ‖a - t‖ ^ 2)
def price (u : V d → ℝ) (x t : V d) := pdf t x * (4 * ‖fderiv ℝ u t‖ ^ 2)

variable {u : V d → ℝ}

lemma sq_support (hc : HasCompactSupport u) : HasCompactSupport (fun t => u t ^ 2) := by
  simp only [sq]
  exact hc.mul_right (f' := u)

lemma int_weighted (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (x a : V d) :
    Integrable (weighted u x a) := by
  have cu := hu.continuous
  have ct : Continuous (weighted u x a) := by unfold weighted pdf; fun_prop
  refine ct.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hc ?_)
  intro t ht
  exact subset_closure (fun he => ht (by simp [weighted, he]))

lemma price_support (hc : HasCompactSupport u) :
    HasCompactSupport (fun t => 4 * ‖fderiv ℝ u t‖ ^ 2) := by
  simp only [sq]
  exact ((hc.fderiv ℝ).norm.mul_right (f' := fun t => ‖fderiv ℝ u t‖)).mul_left
    (f := fun _ => 4)

lemma price_cont (hu : ContDiff ℝ 1 u) :
    Continuous (fun t => 4 * ‖fderiv ℝ u t‖ ^ 2) :=
  continuous_const.mul ((hu.continuous_fderiv one_ne_zero).norm.pow 2)

/-- The only derivative landing on the rule side is the derivative of the normal density.
The two added terms integrate to zero. -/
theorem fixed (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (x a : V d) :
    (∫ t, weighted u x x t) ≤ (∫ t, weighted u x a t) + ∫ t, price u x t := by
  let f := fun t => u t ^ 2
  let g := fun t => pdf t x
  let v := a - x
  have cf : ContDiff ℝ 1 f := hu.pow 2
  have cg : ContDiff ℝ 1 g := pdf_diff x
  have sf : HasCompactSupport f := sq_support hc
  have i₁ : Integrable (fun t => fderiv ℝ f t v * g t) := by
    refine (((cf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      cg.continuous).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact (sf.fderiv ℝ)
    intro t ht
    apply subset_closure
    intro he
    exact ht (by change fderiv ℝ f t v * g t = 0; change fderiv ℝ f t = 0 at he; simp [he])
  have i₂ : Integrable (fun t => f t * fderiv ℝ g t v) :=
    (cf.continuous.mul ((cg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport (sf.mul_right (f' := fun t => fderiv ℝ g t v))
  have i₀ : Integrable (fun t => f t * g t) :=
    (cf.continuous.mul cg.continuous).integrable_of_hasCompactSupport (sf.mul_right (f' := g))
  have ip : Integrable (price u x) :=
    (cg.continuous.mul (price_cont hu)).integrable_of_hasCompactSupport
      ((price_support hc).mul_left (f := g))
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i₁ i₂ i₀
    (fun t _ => cf.differentiable one_ne_zero t) (fun t _ => cg.differentiable one_ne_zero t)
  have he := integral_mono ((int_weighted hu hc x x).add ((i₁.add i₂).const_mul 2))
    ((int_weighted hu hc x a).add ip) (fun t => by
      have hb := bound u hu x v t
      rw [show x + v = a by unfold v; abel] at hb
      exact hb)
  rw [integral_add' (int_weighted hu hc x x) ((i₁.add i₂).const_mul 2),
    integral_const_mul, integral_add' i₁ i₂, h, add_neg_cancel, mul_zero, add_zero,
    integral_add' (int_weighted hu hc x a) ip] at he
  exact he

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Parts
