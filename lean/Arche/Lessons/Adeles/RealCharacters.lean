import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic
import Arche.Lessons.Adeles.LocalCharacters

/-! The characters of the real line: step 2 of `nt.adeles.characters.proof`. -/

open Filter Topology FourierTransform MeasureTheory intervalIntegral
namespace Arche.Lessons.Adeles.RealCharacters
open LocalCharacters

noncomputable section
variable (χ : Dual ℝ)

/-- The character as a complex function. -/
def val (t : ℝ) : ℂ := at' χ t

lemma val_cont : Continuous (val χ) := continuous_subtypeVal.comp (at_cont χ)
lemma val_zero : val χ 0 = 1 := by simp [val]
lemma val_add (x t : ℝ) : val χ (x + t) = val χ x * val χ t := by simp [val, at_add]

/-- There is `δ > 0` with `∫₀^δ χ ≠ 0`. -/
lemma integral_ne : ∃ d > 0, ∫ t in (0:ℝ)..d, val χ t ≠ 0 := by
  have c := (val_cont χ).tendsto 0
  rw [val_zero] at c
  obtain ⟨d, hd, h⟩ := Metric.tendsto_nhds_nhds.mp c (1/2) (by norm_num)
  refine ⟨d/2, by linarith, fun z => ?_⟩
  have b : ‖∫ t in (0:ℝ)..(d/2), (val χ t - 1)‖ ≤ 1/2 * |d/2 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    rw [← dist_eq_norm]
    refine (h ?_).le
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
    linarith [ht.2]
  rw [integral_sub ((val_cont χ).intervalIntegrable _ _) (by simp), z, zero_sub, norm_neg,
    intervalIntegral.integral_const, sub_zero, abs_of_pos (by linarith)] at b
  simp only [norm_smul, norm_one, mul_one, Real.norm_eq_abs] at b
  rw [abs_of_pos (by linarith)] at b
  linarith

/-- `c χ(x) = ∫ₓ^{x+δ} χ`, so `χ` is differentiable. -/
lemma differentiable : Differentiable ℝ (val χ) := by
  obtain ⟨d, _, hc⟩ := integral_ne χ
  set c := ∫ t in (0:ℝ)..d, val χ t
  let F : ℝ → ℂ := fun x => ∫ t in (0:ℝ)..x, val χ t
  have dF : Differentiable ℝ F := fun x =>
    ((val_cont χ).integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt
  have e (x : ℝ) : val χ x = c⁻¹ * (F (x + d) - F x) := by
    have : c * val χ x = F (x + d) - F x := by
      rw [integral_interval_sub_left ((val_cont χ).intervalIntegrable _ _)
        ((val_cont χ).intervalIntegrable _ _), mul_comm, ← intervalIntegral.integral_const_mul]
      simp_rw [← val_add]
      rw [integral_comp_add_left (fun t => val χ t) x, add_zero]
    rw [← this, inv_mul_cancel_left₀ hc]
  rw [show val χ = fun x => c⁻¹ * (F (x + d) - F x) from funext e]
  exact ((dF.comp (differentiable_id.add_const d)).sub dF).const_mul _

/-- `χ'(x) = χ'(0) χ(x)`. -/
lemma derivative (x : ℝ) : HasDerivAt (val χ) (deriv (val χ) 0 * val χ x) x := by
  have h := ((differentiable χ) 0).hasDerivAt
  have h1 : HasDerivAt (fun t => val χ x * val χ (t - x)) (val χ x * deriv (val χ) 0) x := by
    apply HasDerivAt.const_mul
    have h' : HasDerivAt (val χ) (deriv (val χ) 0) (x - x) := by rwa [sub_self]
    exact h'.comp_sub_const x x
  rw [mul_comm]
  convert h1 using 1
  funext t
  rw [← val_add, add_sub_cancel]

/-- `χ(x) = e^{χ'(0)x}`. -/
lemma exponential (x : ℝ) : val χ x = Complex.exp (deriv (val χ) 0 * x) := by
  set a := deriv (val χ) 0 with ha
  let g : ℝ → ℂ := fun x => val χ x * Complex.exp (-(a * x))
  have dg (x : ℝ) : HasDerivAt g 0 x := by
    have e : HasDerivAt (fun x : ℝ => Complex.exp (-(a * x))) (Complex.exp (-(a * x)) * -a) x := by
      have : HasDerivAt (fun x : ℝ => -(a * (x : ℂ))) (-a) x := by
        have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        simpa using (h.const_mul a).fun_neg
      exact this.cexp
    have := (derivative χ x).mul e
    rw [← ha] at this
    convert this using 1
    ring
  have := is_const_of_deriv_eq_zero (fun x => (dg x).differentiableAt) (fun x => (dg x).deriv) x 0
  simp only [g, val_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at this
  rw [Complex.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at this
  exact this

lemma coe_fourier (x y : ℝ) :
    ((𝐞 (-(x * y)) : Circle) : ℂ) = Complex.exp (((-(2 * Real.pi * y) : ℝ) : ℂ) * Complex.I * x) := by
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- Step 2: every character of `ℝ` is `x ↦ e^{-2πixy}` with exactly one `y`. -/
theorem real : ∃! y : ℝ, ∀ x, at' χ x = 𝐞 (-(x * y)) := by
  set a := deriv (val χ) 0 with ha
  have im : a.re = 0 := by
    have h := congrArg norm (exponential χ 1)
    rw [Complex.norm_exp, val, Circle.norm_coe, ← ha] at h
    have := Real.exp_eq_one_iff _ |>.mp h.symm
    simpa using this
  refine ⟨-a.im / (2 * Real.pi), fun x => Subtype.ext ?_, fun y hy => ?_⟩
  · change val χ x = _
    rw [exponential, coe_fourier, ← ha]
    have : -(2 * Real.pi * (-a.im / (2 * Real.pi))) = a.im := by field_simp
    rw [this]
    congr 2
    apply Complex.ext <;> simp [im]
  · have e : val χ = fun x : ℝ => Complex.exp (((-(2 * Real.pi * y) : ℝ) : ℂ) * Complex.I * x) :=
      funext fun x => by rw [← coe_fourier, ← hy]; rfl
    have d : HasDerivAt (val χ) (((-(2 * Real.pi * y) : ℝ) : ℂ) * Complex.I) 0 := by
      rw [e]
      have : HasDerivAt (fun x : ℝ => ((-(2 * Real.pi * y) : ℝ) : ℂ) * Complex.I * x)
          (((-(2 * Real.pi * y) : ℝ) : ℂ) * Complex.I) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul
          (((-(2 * Real.pi * y) : ℝ) : ℂ) * Complex.I)
      simpa using this.cexp
    have := congrArg Complex.im d.deriv
    rw [← ha] at this
    rw [this]
    simp

end
end Arche.Lessons.Adeles.RealCharacters
