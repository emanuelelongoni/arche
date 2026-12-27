import Mathlib

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice2.Volumes

private lemma slice {Y : Type*} [MeasureSpace Y] [SFinite (volume : Measure Y)]
    {E : Set (ℝ × Y)} (hE : MeasurableSet E) {a b : ℝ} (ab : a ≤ b)
    (A : ℝ → ℝ) (c : Continuous A) (pos : ∀ z ∈ Icc a b, 0 ≤ A z)
    (inside : ∀ z ∈ Icc a b, volume (Prod.mk z ⁻¹' E) = ENNReal.ofReal (A z))
    (outside : ∀ z ∉ Icc a b, Prod.mk z ⁻¹' E = ∅) :
    volume E = ENNReal.ofReal (∫ z in a..b, A z) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hE, intervalIntegral.integral_of_le ab,
    Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ofReal_integral_eq_lintegral_ofReal c.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ pos)),
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : z ∈ Icc a b
  · rw [indicator_of_mem h]
    exact inside z h
  simp [outside z h,h]

lemma square (u v s : ℝ) (hs : 0 ≤ s) :
    volume (Icc u (u+s) ×ˢ Icc v (v+s)) = ENNReal.ofReal (s^2) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    add_sub_cancel_left, add_sub_cancel_left, ENNReal.ofReal_pow hs, sq]

private lemma base :
    (∫ z in (-3:ℝ)..3, 9-z^2) = 36 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
  norm_num

private lemma pos {z : ℝ} (h : z ∈ Icc (-3:ℝ) 3) : 0 ≤ 9-z^2 := by
  nlinarith [h.1,h.2]

private lemma within {z r : ℝ} (h : r^2+z^2 ≤ 9) : z ∈ Icc (-3:ℝ) 3 := by
  constructor <;> nlinarith [sq_nonneg r]

-- Coordinates are (height, horizontal position).
def ball : Set (ℝ × ℂ) := {p | ‖p.2‖^2 + p.1^2 ≤ 9}
def cylinders : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1^2 + p.1^2 ≤ 9 ∧ p.2.2^2 + p.1^2 ≤ 9}

theorem certificate :
    (∀ E : Set (ℝ × ℝ × ℝ), MeasurableSet E →
      (∀ z ∈ Icc (0:ℝ) 3, volume (Prod.mk z ⁻¹' E) = ENNReal.ofReal ((3-z)^2)) →
      (∀ z ∉ Icc (0:ℝ) 3, Prod.mk z ⁻¹' E = ∅) → volume E = 9) ∧
    volume ball = ENNReal.ofReal (36 * π) ∧ volume cylinders = 144 := by
  refine ⟨?_, ?_, ?_⟩
  · intro E m h e
    rw [slice m (by norm_num : (0:ℝ) ≤ 3) (fun z => (3-z)^2) (by fun_prop)
      (fun _ _ => sq_nonneg _) h e,
      intervalIntegral.integral_comp_sub_left (fun z : ℝ => z^2) 3, integral_pow]
    norm_num
  · have m : MeasurableSet ball := isClosed_le (by fun_prop) continuous_const |>.measurableSet
    rw [slice m (by norm_num : (-3:ℝ) ≤ 3) (fun z => (9-z^2)*π) (by fun_prop)
      (fun z hz => mul_nonneg (pos hz) pi_pos.le) ?_ ?_, intervalIntegral.integral_mul_const, base]
    · intro z hz
      have eq : Prod.mk z ⁻¹' ball = Metric.closedBall (0:ℂ) (sqrt (9-z^2)) := by
        ext w
        simp only [mem_preimage, ball, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
          Real.le_sqrt (norm_nonneg _) (pos hz)]
        exact le_sub_iff_add_le.symm
      rw [eq, Complex.volume_closedBall, ← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt (pos hz),
        ENNReal.ofReal_mul (pos hz)]
      congr 1
      apply congrArg (fun x : NNReal => (x : ℝ≥0∞))
      apply NNReal.eq
      exact (Real.coe_toNNReal π pi_pos.le).symm
    · intro z hz
      exact eq_empty_of_forall_notMem fun w h => hz (within (r := ‖w‖) h)
  · have m : MeasurableSet cylinders := by
      unfold cylinders
      exact ((isClosed_le (show Continuous (fun p : ℝ × ℝ × ℝ => p.2.1^2 + p.1^2) by fun_prop) (continuous_const (y := 9))).inter
        (isClosed_le (show Continuous (fun p : ℝ × ℝ × ℝ => p.2.2^2 + p.1^2) by fun_prop) (continuous_const (y := 9)))).measurableSet
    rw [slice m (by norm_num : (-3:ℝ) ≤ 3) (fun z => 4*(9-z^2)) (by fun_prop)
      (fun z hz => mul_nonneg (by norm_num) (pos hz)) ?_ ?_,
      intervalIntegral.integral_const_mul, base]
    · norm_num
    · intro z hz
      let r := sqrt (9-z^2)
      have b (x : ℝ) : x^2 + z^2 ≤ 9 ↔ x ∈ Icc (-r) (-r+2*r) := by
        rw [show -r+2*r = r by ring, mem_Icc, ← abs_le]
        unfold r
        rw [Real.le_sqrt (abs_nonneg _) (pos hz), sq_abs]
        exact le_sub_iff_add_le.symm
      have eq : Prod.mk z ⁻¹' cylinders =
          Icc (-r) (-r+2*r) ×ˢ Icc (-r) (-r+2*r) := by
        ext p
        exact and_congr (b p.1) (b p.2)
      rw [eq, square _ _ _ (by unfold r; positivity), mul_pow, show r^2 = 9-z^2 from sq_sqrt (pos hz)]
      norm_num
    · intro z hz
      exact eq_empty_of_forall_notMem fun w h => hz (within (r := w.1) h.1)

end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice2.Volumes
