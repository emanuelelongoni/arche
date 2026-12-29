import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Scale
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Continuity

open Real Set MeasureTheory Filter
open scoped Topology
open Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Shared

open Scale

lemma ok {A : ℝ} (h : A ∈ Icc (0.4:ℝ) 0.8) : Good A := by
  exact ⟨by linarith [h.1], (lt_sqrt (by linarith [h.1])).mpr (by nlinarith [h.1,h.2])⟩

lemma gm {A B t : ℝ} (b : Good B) (ht : t ∈ Ioo (-1:ℝ) 1)
    (h : K B t ≤ K A t) : g A t ≤ g B t := by
  have ht' : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hb := kp b ht
  unfold g
  exact sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left h (by positivity)))

lemma kc {A t : ℝ} (h : A ∈ Icc (0.4:ℝ) 0.8) :
    K 0.4 t ≤ K A t ∨ K 0.8 t ≤ K A t := by
  have lo : 0.4^2 ≤ A^2 := by nlinarith [h.1]
  have hi : A^2 ≤ 0.8^2 := by nlinarith [h.1,h.2]
  unfold K
  rcases le_total ((A^2+0.4^2)*(1+t^2+t^4)) (1+t^2) with l|l
  · left
    linarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr l)]
  · right
    have q : 1+t^2 ≤ (A^2+0.8^2)*(1+t^2+t^4) := by
      apply l.trans
      gcongr; norm_num
    linarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr q)]

lemma cont : ContinuousOn period (Icc (0.4:ℝ) 0.8) := by
  have l := ok (show (0.4:ℝ) ∈ Icc 0.4 0.8 by constructor <;> norm_num)
  have r := ok (show (0.8:ℝ) ∈ Icc 0.4 0.8 by constructor <;> norm_num)
  have c : ContinuousOn (fun A => ∫ t in Ioo (-1:ℝ) 1, g A t) (Icc 0.4 0.8) := by
    refine continuousOn_of_dominated (F := g)
      (fun A h => (both (ok h)).1.aestronglyMeasurable) ?_
      ((both l).1.add (both r).1) ?_
    · intro A h
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g A t from sqrt_nonneg _)]
      rcases kc (t := t) h with k|k
      · exact (gm l ht k).trans (le_add_of_nonneg_right (sqrt_nonneg _))
      · exact (gm r ht k).trans (le_add_of_nonneg_left (sqrt_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
      unfold g
      have cc : ContinuousOn (fun A => 2*(1-t^2)*K A t) (Icc 0.4 0.8) := by
        unfold K
        fun_prop
      exact (continuousOn_const.div cc (fun A h =>
        (mul_pos (mul_pos two_pos ht') (kp (ok h) ht)).ne')).sqrt
  rw [show period = fun A => 2 * ∫ t in Ioo (-1:ℝ) 1, g A t from funext Scale.repr]
  exact continuousOn_const.mul c

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Continuity
