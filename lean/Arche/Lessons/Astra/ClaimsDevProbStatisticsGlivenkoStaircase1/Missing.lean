import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase1.Missing
open MeasureTheory ProbabilityTheory

/-- All functions from draw positions to observation indices are equally likely.
The count follows Statistics.FalseBootstrap.missed, with a strict exponential bound. -/
theorem m3 (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    let P : Measure (Fin n → Fin n) := uniformOn Set.univ
    IsProbabilityMeasure P ∧
    P.real {J | ∀ j, J j ≠ i} = (1 - 1 / (n : ℝ)) ^ n ∧
    (1 - 1 / (n : ℝ)) ^ n < 1 / Real.exp 1 := by
  intro P
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : NeZero n := ⟨by omega⟩
  refine ⟨by unfold P; infer_instance, ?_, ?_⟩
  · have event : {J : Fin n → Fin n | ∀ j, J j ≠ i} =
        (Fintype.piFinset fun _ : Fin n => Finset.univ.erase i : Finset (Fin n → Fin n)) := by
      ext J
      simp
    unfold P
    rw [event, measureReal_def, uniformOn_univ, Measure.count_apply_finset,
      Fintype.card_piFinset_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    push_cast [Nat.cast_sub hn]
    rw [← div_pow, sub_div, div_self n0.ne']
  · have strict : 1 - 1 / (n : ℝ) < Real.exp (-(1 / n)) := by
      rw [sub_eq_add_neg, add_comm]
      exact Real.add_one_lt_exp (neg_ne_zero.mpr (one_div_ne_zero n0.ne'))
    have pos : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one n0]
      exact_mod_cast hn
    have bound := pow_lt_pow_left₀ strict pos (show n ≠ 0 by omega)
    rw [← Real.exp_natCast_mul, show (n : ℝ) * -(1 / n) = -1 by field_simp, Real.exp_neg,
      ← one_div] at bound
    exact bound

end Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase1.Missing
