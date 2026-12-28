import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Once

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section

/-- Squaring the density estimate reduces its maximum to t ≤ exp (t - 1). -/
lemma density (x μ : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    |x-μ| * gaussianPDFReal μ v x ≤ 1 / √(2*π*exp 1) := by
  have hp : (0 : ℝ) < v := hv
  let t := (x-μ)^2 / (v:ℝ)
  have he : t * exp (-t) * exp 1 ≤ 1 := by
    calc
      _ ≤ exp (t-1) * exp (-t) * exp 1 := by
        have h : t ≤ exp (t-1) := by linarith [add_one_le_exp (t-1)]
        gcongr
      _ = 1 := by rw [← exp_add, ← exp_add, show t-1 + -t + 1 = 0 by ring, exp_zero]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_sq_le_sq _ zero_le_one
  rw [gaussianPDFReal_def, mul_pow, mul_pow, mul_pow, sq_abs, inv_pow,
    sq_sqrt (by positivity), sq_sqrt (by positivity), sq (exp _), ← exp_add,
    show -(x-μ)^2/(2*(v:ℝ)) + -(x-μ)^2/(2*(v:ℝ)) = -t by unfold t; ring, one_pow]
  apply le_trans _ he
  unfold t
  exact le_of_eq (by field_simp)

def bad (μ : ℝ) := {x : ℝ | 11*|x| < |x-μ|}

lemma bad_meas (μ : ℝ) : MeasurableSet (bad μ) :=
  measurableSet_lt (by fun_prop) (by fun_prop)

lemma geometry (μ x : ℝ) (h : x ∈ bad μ) :
    x ∈ Icc (-μ/120 - 11*|μ|/120) (-μ/120 + 11*|μ|/120) ∧
    11*|μ|/12 ≤ |x-μ| := by
  change 11*|x| < |x-μ| at h
  rw [mem_Icc]
  simp only [abs_eq_max_neg] at *
  grind

lemma bound (μ : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    (gaussianReal μ v).real (bad μ) ≤ 1 / (5 * √(2*π*exp 1)) := by
  by_cases hm : μ = 0
  · have eq : bad μ = ∅ := by
      ext x
      simp only [bad, mem_ofPred_eq, hm, sub_zero, notMem_empty, iff_false, not_lt]
      linarith [abs_nonneg x]
    rw [eq, measureReal_empty]
    positivity
  let D := 11*|μ|/12
  have hd : 0 < D := by unfold D; positivity
  let a := -μ/120 - 11*|μ|/120
  let b := -μ/120 + 11*|μ|/120
  have hab : a ≤ b := by unfold a b; linarith [abs_nonneg μ]
  have sub : bad μ ⊆ Icc a b := fun x hx => (geometry μ x hx).1
  have fin : volume (bad μ) ≠ ⊤ :=
    ne_of_lt ((measure_mono sub).trans_lt measure_Icc_lt_top)
  have len : volume.real (bad μ) ≤ D/5 := by
    refine (measureReal_mono sub measure_Icc_lt_top.ne).trans ?_
    rw [volume_real_Icc_of_le hab]
    unfold a b D
    exact le_of_eq (by ring)
  let C := 1 / √(2*π*exp 1)
  have hc : 0 ≤ C := by unfold C; positivity
  rw [Measure.real, gaussianReal_apply_eq_integral _ hv.ne',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ _ in bad μ, C := by
      refine setIntegral_mono_on ((integrable_gaussianPDFReal _ _).const_mul D).integrableOn
        (integrableOn_const fin) (bad_meas _) ?_
      intro x hx
      exact (mul_le_mul_of_nonneg_right (geometry μ x hx).2 (gaussianPDFReal_nonneg _ _ _)).trans
        (density x μ v hv)
    _ = volume.real (bad μ) * C := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ D/5*C := mul_le_mul_of_nonneg_right len hc
    _ = _ := by unfold C; ring

lemma numeric : 0.95 < 1 - 1 / (5 * √(2*π*exp 1)) := by
  have sq : 4^2 < 2*π*exp 1 := by
    nlinarith [pi_gt_d2, exp_one_gt_d9]
  have h := sqrt_lt_sqrt (by norm_num) sq
  rw [sqrt_sq (by norm_num : (0:ℝ) ≤ 4)] at h
  rw [lt_sub_comm, div_lt_iff₀ (by positivity)]
  linarith

/-- Single-measurement coverage, uniformly in the mean and positive standard deviation. -/
theorem certificate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hx : HasLaw X (gaussianReal μ (NNReal.mk (σ^2) (sq_nonneg _))) P) :
    1 - 1 / (5 * √(2*π*exp 1)) ≤ P.real {ω | |X ω - μ| ≤ 11*|X ω|} ∧
    0.95 < 1 - 1 / (5 * √(2*π*exp 1)) := by
  refine ⟨?_, numeric⟩
  have eq : {ω | |X ω - μ| ≤ 11*|X ω|} = X ⁻¹' (bad μ)ᶜ := by
    ext ω
    simp [bad]
  rw [eq, ← map_measureReal_apply_of_aemeasurable hx.aemeasurable (bad_meas μ).compl,
    hx.map_eq, measureReal_compl (bad_meas μ), probReal_univ]
  have hv : 0 < NNReal.mk (σ^2) (sq_nonneg _) := by
    change (0:ℝ) < σ^2
    positivity
  exact sub_le_sub_left (bound μ _ hv) 1

end
end Arche.Lessons.Astra.ClaimsStraightLine1.Once
