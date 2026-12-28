import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Factor

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ}

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def risk (μ : Measure Ω) (θ : V d) (e : Ω → V d) (c : ℝ) :=
  ∫ z, ‖c • (θ + e z) - θ‖^2 ∂μ

private lemma one {X : Ω → ℝ} (mem : MemLp X 2 μ) (h : (∫ z, X z ∂μ) = 0)
    (hv : Var[X; μ] = 1) (c t : ℝ) :
    Integrable (fun z => (c * (t + X z) - t)^2) μ ∧
    (∫ z, (c * (t + X z) - t)^2 ∂μ) = c^2 + (1-c)^2 * t^2 := by
  rw [variance_eq_integral mem.aestronglyMeasurable.aemeasurable,h] at hv
  simp only [sub_zero] at hv
  have he : (fun z => c * (t + X z) - t) = fun z => c * X z + (c-1)*t := by
    ext z; ring
  simp_rw [show ∀ z, c * (t + X z) - t = c * X z + (c-1)*t from congrFun he]
  refine ⟨((mem.const_mul c).add (memLp_const _)).integrable_sq,?_⟩
  simp_rw [add_sq,mul_pow,show ∀ z, 2 * (c * X z) * ((c-1)*t) = (2*c*((c-1)*t)) * X z by
    intro z; ring]
  have ma := mem.integrable_sq.const_mul (c^2)
  have mb := (mem.integrable (by norm_num)).const_mul (2*c*((c-1)*t))
  have mab : Integrable (fun x => c ^ 2 * X x ^ 2 + 2*c*((c-1)*t)*X x) μ := ma.add mb
  rw [integral_add mab (integrable_const _), integral_add ma mb,
    integral_const_mul, integral_const_mul, hv, h]
  simp [show (c-1)^2 = (1-c)^2 by ring]

theorem formula (θ : V d) (e : Ω → V d)
    (mem : ∀ i, MemLp (fun z => e z i) 2 μ)
    (h : ∀ i, (∫ z, e z i ∂μ) = 0)
    (hv : ∀ i, Var[fun z => e z i; μ] = 1) (c : ℝ) :
    risk μ θ e c = c^2*d + (1-c)^2 * ‖θ‖^2 := by
  simp only [risk,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,
    PiLp.sub_apply,PiLp.smul_apply,PiLp.add_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ => (one (mem i) (h i) (hv i) c (θ i)).1]
  simp_rw [fun i => (one (mem i) (h i) (hv i) c (θ i)).2]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [mul_comm]

theorem certificate (θ : V 4) (hs : ‖θ‖^2 = 4) (e : Ω → V 4)
    (normal : ∀ i, HasLaw (fun z => e z i) (gaussianReal 0 1) μ) :
    (∀ c, risk μ θ e c = c^2*4 + (1-c)^2*4) ∧
    risk μ θ e 1 = 4 ∧ risk μ θ e (1/2) = 2 ∧ risk μ θ e 0 = 4 ∧
    ‖θ‖^2 / (‖θ‖^2 + 4) = 1/2 ∧
    (∀ c : ℝ, c ≠ 1/2 → risk μ θ e (1/2) < risk μ θ e c) := by
  have eq (c : ℝ) : risk μ θ e c = c^2*4 + (1-c)^2*4 := by
    rw [formula θ e (fun i => (normal i).memLp (memLp_id_gaussianReal' 2 (by simp)))
      (fun i => (normal i).integral_eq.trans integral_id_gaussianReal)
      (fun i => by rw [(normal i).variance_eq,variance_id_gaussianReal]; norm_num),hs]
    norm_num
  refine ⟨eq,by norm_num [eq],by norm_num [eq],by norm_num [eq],by norm_num [hs],?_⟩
  intro c hc
  rw [eq,eq]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc)]

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Factor
