import Arche.Lessons.GaussianVectors.Quadrant

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Measurements

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
noncomputable section

def W (c : ℝ) := {t : ℝ | |sin (t + π/4)| ≤ c * |cos (t + π/4)|}

lemma meas (c : ℝ) : MeasurableSet (W c) :=
  measurableSet_le (by fun_prop) (by fun_prop)

lemma piece (c : ℝ) :
    W c ∩ Ioo (-3*π/4) (π/4) = Icc (-arctan c - π/4) (arctan c - π/4) := by
  ext t
  have equ (ht : t ∈ Ioo (-3*π/4) (π/4)) :
      t ∈ W c ↔ t ∈ Icc (-arctan c - π/4) (arctan c - π/4) := by
    have hl : -(π/2) < t + π/4 := by linarith [ht.1]
    have hu : t + π/4 < π/2 := by linarith [ht.2]
    have pos := cos_pos_of_mem_Ioo ⟨hl,hu⟩
    change |sin (t + π/4)| ≤ c * |cos (t + π/4)| ↔ _
    rw [← div_le_iff₀ (abs_pos.mpr pos.ne'), ← abs_div, ← tan_eq_sin_div_cos,
      abs_le, ← arctan_le_arctan_iff, ← arctan_le_arctan_iff (x := tan (t + π/4)),
      arctan_neg, arctan_tan hl hu, mem_Icc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  constructor
  · exact fun h => (equ h.2).mp h.1
  · intro h
    have ht : t ∈ Ioo (-3*π/4) (π/4) := by
      constructor <;> linarith [h.1,h.2,arctan_lt_pi_div_two c]
    exact ⟨(equ ht).mpr h, ht⟩

lemma length (c : ℝ) (hc : 0 ≤ c) :
    volume.real (W c ∩ Ioo (-π) π) = 4 * arctan c := by
  let f := (W c).indicator (1 : ℝ → ℝ)
  have periodic : Function.Periodic f π := by
    intro x
    simp [f, indicator, W, show x + π + π/4 = x+π/4+π by ring]
  have int (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (measure_Ioc_lt_top.ne)).indicator (meas c)
  have calcInt (a b : ℝ) (h : a ≤ b) :
      (∫ x in a..b, f x) = volume.real (W c ∩ Ioo a b) := by
    rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo, show f = (W c).indicator (1 : ℝ → ℝ) from rfl,
      integral_indicator_one (meas c), Measure.real, Measure.restrict_apply (meas c)]
    rfl
  have half (a : ℝ) : (∫ x in a..a+π, f x) = 2 * arctan c := by
    rw [periodic.intervalIntegral_add_eq a (-3*π/4), show -3*π/4+π = π/4 by ring,
      calcInt _ _ (by linarith [pi_pos]), piece c, volume_real_Icc_of_le
        (by linarith [arctan_nonneg.mpr hc])]
    ring
  rw [← calcInt _ _ (by linarith [pi_pos]),
    ← intervalIntegral.integral_add_adjacent_intervals (int (-π) 0) (int 0 π)]
  have l := half (-π)
  have r := half 0
  rw [neg_add_cancel] at l
  rw [zero_add] at r
  linarith

def event (c : ℝ) := {z : ℝ × ℝ | |z.1 + z.2| ≤ c * |z.1 - z.2|}

lemma event_meas (c : ℝ) : MeasurableSet (event c) :=
  measurableSet_le (by fun_prop) (by fun_prop)

lemma polar (c : ℝ) (hc : 0 ≤ c) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real (event c) = 2/π * arctan c := by
  rw [Measure.real, Arche.Lessons.GaussianVectors.Quadrant.uniform (event_meas c) (meas c)]
  · rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity),
      ← Measure.real, length c hc]
    ring
  intro r t hr _
  have s : 0 < √2 / 2 := by positivity
  change |r*cos t + r*sin t| ≤ c * |r*cos t - r*sin t| ↔
    |sin (t+π/4)| ≤ c * |cos (t+π/4)|
  rw [sin_add, cos_add, sin_pi_div_four, cos_pi_div_four,
    ← mul_add, ← mul_sub,
    show sin t * (√2/2) + cos t * (√2/2) = √2/2 * (cos t + sin t) by ring,
    ← sub_mul, mul_comm (cos t - sin t) (√2/2),
    abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos s, abs_of_pos hr,
    mul_left_comm c r, mul_left_comm c (√2/2), mul_le_mul_iff_right₀ hr,
    mul_le_mul_iff_right₀ s]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {μ σ : ℝ}

omit [IsProbabilityMeasure P] in
lemma standard (hσ : 0 < σ)
    (hx : HasLaw X (gaussianReal μ (NNReal.mk (σ^2) (sq_nonneg _))) P) :
    HasLaw (fun ω => (X ω - μ)/σ) (gaussianReal 0 1) P := by
  have hn : (NNReal.mk (σ^2) (sq_nonneg _) : ℝ≥0) ≠ 0 := by
    intro he
    exact (sq_pos_of_pos hσ).ne' (congrArg (fun q : ℝ≥0 => (q : ℝ)) he)
  have h := gaussianReal_div_const (gaussianReal_sub_const hx μ) σ
  have he : (NNReal.mk (σ^2) (sq_nonneg _) : ℝ≥0) / NNReal.mk (σ^2) (sq_nonneg _) = 1 := div_self hn
  rw [he, sub_self, zero_div] at h
  exact h

/-- Two normal measurements with any common mean and positive standard deviation.
Standardization preserves independence. After a 45° rotation, the
two opposite sectors each have angular width twice the arctangent. -/
theorem certificate (hσ : 0 < σ)
    (hx : HasLaw X (gaussianReal μ (NNReal.mk (σ^2) (sq_nonneg _))) P)
    (hy : HasLaw Y (gaussianReal μ (NNReal.mk (σ^2) (sq_nonneg _))) P)
    (hi : IndepFun X Y P) (c : ℝ) (hc : 0 ≤ c) :
    P.real {ω | |(X ω + Y ω)/2 - μ| ≤ c * |X ω - Y ω|/2} = 2/π * arctan c := by
  let A (x : ℝ) := (x-μ)/σ
  have ma : Measurable A := by unfold A; fun_prop
  have sx := standard hσ hx
  have sy := standard hσ hy
  let Z (ω : Ω) := (A (X ω), A (Y ω))
  have hz : P.map Z = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    ((hi.comp ma ma).map_prod_eq_prod_map_map sx.aemeasurable sy.aemeasurable).trans
      (by rw [sx.map_eq, sy.map_eq])
  have eq : {ω | |(X ω + Y ω)/2 - μ| ≤ c * |X ω - Y ω|/2} = Z ⁻¹' event c := by
    ext ω
    change |(X ω + Y ω)/2 - μ| ≤ c * |X ω - Y ω|/2 ↔
      |A (X ω) + A (Y ω)| ≤ c * |A (X ω) - A (Y ω)|
    unfold A
    rw [← add_div, ← sub_div, sub_sub_sub_cancel_right,
      show X ω - μ + (Y ω - μ) = 2*((X ω + Y ω)/2 - μ) by ring,
      abs_div, abs_div, abs_mul, abs_of_pos hσ, abs_of_pos (by norm_num : (0:ℝ) < 2),
      ← mul_div_assoc, div_le_div_iff_of_pos_right hσ]
    constructor <;> intro h <;> linarith
  rw [eq, Measure.real, ← Measure.map_apply_of_aemeasurable
    (show AEMeasurable Z P from sx.aemeasurable.prodMk sy.aemeasurable) (event_meas c), hz]
  exact polar c hc

end
end Arche.Lessons.Astra.ClaimsStraightLine1.Measurements
