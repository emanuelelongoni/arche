import Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Moving

open MeasureTheory Set Shared
open scoped ENNReal

noncomputable section

private def interval (b : ℝ) (n : ℕ) :=
  Ico ((n:ℝ)+1) ((n:ℝ)+1+((n:ℝ)+1)^b)

private theorem separate {b x : ℝ} (hb : b ≤ 0) {n m : ℕ}
    (hn : x ∈ interval b n) (hm : x ∈ interval b m) : n ≤ m := by
  by_contra! h
  have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast h
  have le := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ (m:ℝ)+1 by simp) hb
  obtain ⟨hl, _⟩ := hn
  obtain ⟨_, hr⟩ := hm
  linarith

private theorem as_sum (a b : ℝ) (hb : b ≤ 0) (x : ℝ) :
    roof (moving a b) x = ∑' n, ENNReal.ofReal (moving a b n x) := by
  have zero (n : ℕ) (hn : x ∉ interval b n) : ENNReal.ofReal (moving a b n x) = 0 := by
    erw [moving, indicator_of_notMem hn, ENNReal.ofReal_zero]
  unfold roof
  by_cases h : ∃ n, x ∈ interval b n
  · obtain ⟨n, hn⟩ := h
    have off (m : ℕ) (hm : m ≠ n) : ENNReal.ofReal (moving a b m x) = 0 :=
      zero m (fun he => hm (le_antisymm (separate hb he hn) (separate hb hn he)))
    rw [tsum_eq_single n off]
    refine le_antisymm (iSup_le fun m => ?_) (le_iSup (fun i => ENNReal.ofReal (moving a b i x)) n)
    by_cases hm : m = n
    · rw [hm]
    · rw [off m hm]
      exact zero_le
  · push Not at h
    simp [fun n => zero n (h n)]

private theorem area (a b : ℝ) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (moving a b n x)) = ENNReal.ofReal (((n:ℝ)+1)^(a+b)) := by
  have E : (fun x => ENNReal.ofReal (moving a b n x)) =
      (interval b n).indicator (fun _ => ENNReal.ofReal (((n:ℝ)+1)^a)) := by
    funext x
    by_cases h : x ∈ interval b n
    · erw [moving, indicator_of_mem h, indicator_of_mem h]
    · erw [moving, indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]
  rw [E, interval, lintegral_indicator measurableSet_Ico, setLIntegral_const,
    Real.volume_Ico, add_sub_cancel_left, Real.rpow_add (by positivity),
    ENNReal.ofReal_mul (by positivity)]

private theorem narrow (a b : ℝ) (hb : b ≤ 0) :
    (∫⁻ x, roof (moving a b) x) < ∞ ↔ a+b < -1 := by
  have hm (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (moving a b n x)) volume :=
    (measurable_const.indicator measurableSet_Ico).ennreal_ofReal.aemeasurable
  simp_rw [as_sum a b hb]
  rw [lintegral_tsum hm]
  simp_rw [area]
  rw [← Real.summable_nat_rpow, ← summable_nat_add_iff 1]
  simp only [Nat.cast_add, Nat.cast_one]
  refine ⟨fun h => ?_, fun h => h.tsum_ofReal_lt_top⟩
  have hpos (n : ℕ) : 0 ≤ ((n:ℝ)+1)^(a+b) := by positivity
  simpa only [ENNReal.toReal_ofReal (hpos _)] using ENNReal.summable_toReal h.ne

/-- The unit blocks sit inside the longer blocks of the same height. -/
private theorem lower (a b : ℝ) (hb : 0 ≤ b) (x : ℝ) :
    roof (moving a 0) x ≤ roof (moving a b) x := by
  refine iSup_mono fun n => ?_
  by_cases h : x ∈ interval 0 n
  · have h' : x ∈ interval b n :=
      ⟨h.1, h.2.trans_le (add_le_add_right
        (Real.rpow_le_rpow_of_exponent_le (by simp) hb) _)⟩
    erw [moving, indicator_of_mem h, moving, indicator_of_mem h']
  · erw [moving, indicator_of_notMem h, ENNReal.ofReal_zero]
    exact zero_le

/-- On the nth block x/2 is no larger than n+1, so a decreasing power of x/2
bounds every block simultaneously. -/
private theorem upper (a b : ℝ) (hb : b ≤ 1) (ha : a < -1) :
    (∫⁻ x, roof (moving a b) x) < ∞ := by
  let g : ℝ → ℝ := fun x => (1/2 : ℝ)^a * (Ioi (1/2:ℝ)).indicator (fun y => y^a) x
  have int : Integrable g :=
    ((integrableOn_Ioi_rpow_of_lt ha (by norm_num : (0:ℝ) < 1/2)).integrable_indicator
      measurableSet_Ioi).const_mul _
  have bound (x : ℝ) : roof (moving a b) x ≤ ‖g x‖ₑ := by
    refine iSup_le fun n => ?_
    by_cases h : x ∈ interval b n
    · have hpow : ((n:ℝ)+1)^b ≤ (n:ℝ)+1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ)+1 by simp) hb
      obtain ⟨hl, hr⟩ := h
      have hx : 1/2 < x := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (Real.ofReal_le_eNorm (g x))
      unfold g
      rw [moving, indicator_of_mem (show x ∈ Ico _ _ from ⟨hl, hr⟩),
        indicator_of_mem (show x ∈ Ioi (1/2:ℝ) from hx), ← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    · erw [moving, indicator_of_notMem h, ENNReal.ofReal_zero]
      exact zero_le
  exact lt_of_le_of_lt (lintegral_mono bound) int.hasFiniteIntegral

theorem finite (a b : ℝ) (hb : b ≤ 1) :
    (∫⁻ x, roof (moving a b) x) < ∞ ↔ (b ≤ 0 ∧ a+b < -1) ∨ (0 < b ∧ a < -1) := by
  rcases le_or_gt b 0 with h | h
  · simp [narrow a b h, h, not_lt.mpr h]
  · simp only [not_le.mpr h, false_and, false_or, h, true_and]
    refine ⟨fun hf => ?_, upper a b hb⟩
    have hu := lt_of_le_of_lt (lintegral_mono (lower a b h.le)) hf
    simpa using (narrow a 0 le_rfl).mp hu

end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Moving
