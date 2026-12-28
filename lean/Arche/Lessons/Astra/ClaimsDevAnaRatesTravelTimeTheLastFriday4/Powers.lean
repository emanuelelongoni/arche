import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday4.Powers

open MeasureTheory Filter Set
open scoped Topology

lemma doubling (p b : ℝ) (hb : 0 < b) :
    (∫ s in 2*b..4*b, s ^ (-p)) =
    (2 : ℝ) ^ (1-p) * ∫ s in b..2*b, s ^ (-p) := by
  have sub := intervalIntegral.integral_comp_mul_left (a := b) (b := 2*b)
    (fun s : ℝ => s ^ (-p)) (show (2 : ℝ) ≠ 0 by norm_num)
  rw [smul_eq_mul, show (2 : ℝ) * (2*b) = 4*b by ring] at sub
  have factor : (∫ s in b..2*b, ((2 : ℝ)*s) ^ (-p)) =
      ∫ s in b..2*b, (2 : ℝ) ^ (-p) * s ^ (-p) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith : b ≤ 2*b)] at hs
    exact Real.mul_rpow (by norm_num) (hb.le.trans hs.1)
  rw [intervalIntegral.integral_const_mul] at factor
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
    mul_assoc, ← factor, sub]
  ring

lemma halving (p b : ℝ) (hb : 0 < b) :
    (∫ s in b/4..b/2, s ^ (-p)) =
    (2 : ℝ) ^ (p-1) * ∫ s in b/2..b, s ^ (-p) := by
  have h := doubling p (b/4) (by positivity)
  rw [show 2*(b/4) = b/2 by ring, show 4*(b/4) = b by ring] at h
  rw [h, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show p-1+(1-p) = 0 by ring, Real.rpow_zero, one_mul]



theorem tail (p a : ℝ) (ha : 0 < a) :
    (1 < p → IntegrableOn (fun s : ℝ => s ^ (-p)) (Ioi a) ∧
      (∫ s in Ioi a, s ^ (-p)) = a ^ (1-p) / (p-1) ∧
      Tendsto (fun b : ℝ => ∫ s in a..b, s ^ (-p)) atTop (𝓝 (a ^ (1-p) / (p-1)))) ∧
    (p ≤ 1 → Tendsto (fun b : ℝ => ∫ s in a..b, s ^ (-p)) atTop atTop) := by
  constructor
  · intro hp
    have hi := integrableOn_Ioi_rpow_of_lt (neg_lt_neg hp) ha
    have eq : (∫ s in Ioi a, s ^ (-p)) = a ^ (1-p) / (p-1) := by
      rw [integral_Ioi_rpow_of_lt (neg_lt_neg hp) ha, show -p + 1 = 1 - p by ring,
        show p - 1 = -(1 - p) by ring, div_neg, neg_div]
    refine ⟨hi, eq, ?_⟩
    rw [← eq]
    exact intervalIntegral_tendsto_integral_Ioi a hi tendsto_id
  · intro hp
    rcases hp.eq_or_lt with rfl | hl
    · refine (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const ha)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      simpa [Real.rpow_neg_one, one_div] using (integral_one_div_of_pos ha hb).symm
    · have h : 0 < -p + 1 := by linarith
      refine ((tendsto_atTop_add_const_right atTop (-(a ^ (-p+1))) (tendsto_rpow_atTop h)).atTop_div_const h).congr' ?_
      exact Eventually.of_forall fun b => by
        dsimp only
        rw [integral_rpow (Or.inl (by linarith : -1 < -p)), sub_eq_add_neg]


open Real

theorem origin (p a : ℝ) (ha : 0 < a) :
    (p < 1 → IntervalIntegrable (fun s : ℝ => s ^ (-p)) volume 0 a ∧
      (∫ s in (0:ℝ)..a, s^(-p)) = a^(1-p)/(1-p)) ∧
    (1 ≤ p → Tendsto (fun b : ℝ => ∫ s in b..a, s^(-p)) (𝓝[>] 0) atTop) := by
  have away (b : ℝ) (hb : 0 < b) : (0:ℝ) ∉ uIcc b a :=
    fun h => not_le.mpr (lt_min hb ha) h.1
  constructor
  · intro hp
    refine ⟨intervalIntegral.intervalIntegrable_rpow' (by linarith), ?_⟩
    rw [integral_rpow (Or.inl (by linarith)), show -p+1=1-p by ring,
      Real.zero_rpow (by linarith : 1-p ≠ 0), sub_zero]
  · intro hp
    rcases hp.eq_or_lt with rfl|hp
    · refine (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop ha)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      simp only [Function.comp_apply, Real.rpow_neg_one, integral_inv (away b hb), div_eq_mul_inv]
    · have ht := tendsto_atTop_add_const_right _ (-(a^(1-p)))
        (tendsto_rpow_neg_nhdsGT_zero (show 1-p < 0 by linarith))
      refine (ht.atTop_div_const (show 0 < p-1 by linarith)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      rw [integral_rpow (Or.inr ⟨by linarith,away b hb⟩), show -p+1=1-p by ring]
      rw [← sub_eq_add_neg, ← neg_sub 1 p, div_neg, ← neg_div, neg_sub]

theorem certificate (p a : ℝ) (ha : 0 < a) :
    ((1 < p → IntegrableOn (fun s : ℝ => s ^ (-p)) (Ioi a) ∧
      (∫ s in Ioi a, s ^ (-p)) = a ^ (1-p) / (p-1) ∧
      Tendsto (fun b : ℝ => ∫ s in a..b, s ^ (-p)) atTop (𝓝 (a ^ (1-p) / (p-1)))) ∧
    (p ≤ 1 → Tendsto (fun b : ℝ => ∫ s in a..b, s ^ (-p)) atTop atTop)) ∧
    ((p < 1 → IntervalIntegrable (fun s : ℝ => s ^ (-p)) volume 0 a ∧
      (∫ s in (0:ℝ)..a, s^(-p)) = a^(1-p)/(1-p)) ∧
    (1 ≤ p → Tendsto (fun b : ℝ => ∫ s in b..a, s^(-p)) (𝓝[>] 0) atTop)) ∧
    ∀ b : ℝ, 0 < b →
      (∫ s in 2*b..4*b, s ^ (-p)) = (2 : ℝ) ^ (1-p) * (∫ s in b..2*b, s ^ (-p)) ∧
      (∫ s in b/4..b/2, s ^ (-p)) = (2 : ℝ) ^ (p-1) * ∫ s in b/2..b, s ^ (-p) :=
  ⟨tail p a ha, origin p a ha, fun b hb => ⟨doubling p b hb, halving p b hb⟩⟩

end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday4.Powers
