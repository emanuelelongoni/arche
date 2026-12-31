import Mathlib

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting2.Bell

def law : Measure ℝ := volume.restrict (Icc 0 1)

/-- Time `n + 1` rings if the uniform draw is below its reciprocal. -/
def rings (n : ℕ) : Set ℝ := Iio (1 / ((n : ℝ) + 1))

theorem rings_iff {u : ℝ} (hu : 0 < u) (n : ℕ) :
    u ∈ rings n ↔ ((n : ℝ) + 1) < 1 / u := by
  change u < 1 / ((n : ℝ) + 1) ↔ _
  rw [lt_div_iff₀ (by positivity), lt_div_iff₀ hu, mul_comm]

theorem ringsAtZero (n : ℕ) : (0 : ℝ) ∈ rings n := by
  change (0 : ℝ) < 1 / ((n : ℝ) + 1)
  positivity

theorem noRingAtOne (n : ℕ) : (1 : ℝ) ∉ rings n := by
  rw [rings_iff (by norm_num)]
  simp

theorem oneThrow :
    (∀ n, law (rings n) = ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∧
    (∀ᵐ u ∂law, {n | u ∈ rings n}.Finite) ∧
    (∫⁻ u, ∑' n, (rings n).indicator 1 u ∂law) = ∞ := by
  have event (n : ℕ) : MeasurableSet (rings n) := measurableSet_Iio
  have probability (n : ℕ) : law (rings n) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [law, Measure.restrict_apply (event n), rings]
    have leOne : (1 / ((n : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have eq : Iio (1 / ((n : ℝ) + 1)) ∩ Icc 0 1 = Ico 0 (1 / ((n : ℝ) + 1)) := by
      ext u
      simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans leOne⟩⟩
    rw [eq, Real.volume_Ico, sub_zero]
  have positive : ∀ᵐ u ∂law, 0 < u := by
    have nonpositive : MeasurableSet {u : ℝ | ¬ 0 < u} :=
      (measurableSet_Ioi (a := (0 : ℝ))).compl
    rw [ae_iff, law, Measure.restrict_apply nonpositive]
    have eq : {u : ℝ | ¬ 0 < u} ∩ Icc 0 1 = {0} := by
      ext u
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_singleton_iff, not_lt]
      constructor
      · intro h
        linarith [h.1, h.2.1]
      · rintro rfl
        norm_num
    rw [eq]
    simp
  refine ⟨probability, positive.mono ?_, ?_⟩
  · intro u hu
    obtain ⟨bound, hb⟩ := exists_nat_gt (1 / u)
    refine (finite_lt_nat bound).subset ?_
    intro n hn
    simp only [mem_ofPred_eq, rings, mem_Iio] at hn
    have less : (n : ℝ) < 1 / u := by
      have h := (rings_iff hu n).1 hn
      linarith
    exact_mod_cast less.trans hb
  · rw [lintegral_tsum fun n => (measurable_one.indicator (event n)).aemeasurable]
    simp_rw [lintegral_indicator_one (event _), probability]
    by_contra ht
    have finite := ENNReal.summable_toReal ht
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    have realValue (n : ℕ) : (ENNReal.ofReal (1 / ((n : ℝ) + 1))).toReal =
        1 / ((n : ℝ) + 1) := ENNReal.toReal_ofReal (by positivity)
    simpa only [Nat.cast_add, Nat.cast_one, realValue] using finite

end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting2.Bell
