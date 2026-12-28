import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared
import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Size

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Tail
open Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared
open Set MeasureTheory Filter Topology

private lemma width_pos (m : Mode) (q : ℝ) (n : ℕ) : 0 < width m q n := by
  cases m <;> simp [width, positive]

private lemma formula (m : Mode) (p q M : ℝ) (n : ℕ) :
    (∫ x in {x | M < bar m p q n x}, bar m p q n x) =
      if M < power p n then power p n * width m q n else 0 := by
  obtain ⟨hm, hv⟩ := Size.size m q n
  unfold bar
  rw [setIntegral_indicator hm]
  split_ifs with h
  · rw [inter_eq_right.mpr (by intro x hx; simpa [hx] using h),
        setIntegral_const, Measure.real, hv, ENNReal.toReal_ofReal (width_pos m q n).le,
        smul_eq_mul, mul_comm]
  · have he : {x | M < (block m q n).indicator (fun _ => power p n) x} ∩ block m q n = ∅ := by
      ext x
      by_cases hx : x ∈ block m q n <;> simp [hx, h]
    rw [he, setIntegral_empty]

theorem tail (m : Mode) (p q : ℝ) : tails m p q ↔ p ≤ 0 ∨ vanishes m p q := by
  unfold tails
  simp_rw [formula]
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hp => ?_
    have ht : Tendsto (power p) atTop atTop :=
      (tendsto_rpow_atTop (lt_of_not_ge hp)).comp base_top
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans (mul_pos (positive p n) (width_pos m q n))
    · intro b hb
      obtain ⟨M, hM⟩ := h b hb
      filter_upwards [ht.eventually (eventually_gt_atTop M)] with n hn
      simpa only [ite_eq_left hn] using hM n
  · intro h ε hε
    by_cases hp : p ≤ 0
    · refine ⟨1, fun n => ?_⟩
      have h : power p n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by simp) hp
      rwa [ite_eq_right h.not_gt]
    · have hv := h.resolve_left hp
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually (gt_mem_nhds hε))
      refine ⟨power p N, fun n => ?_⟩
      split_ifs with h
      · apply hN
        by_contra! hlt
        exact h.not_ge (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hlt.le 1) (lt_of_not_ge hp).le)
      · exact hε

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Tail
