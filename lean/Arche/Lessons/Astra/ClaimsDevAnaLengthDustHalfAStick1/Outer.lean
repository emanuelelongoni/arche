import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Outer

open MeasureTheory Set
open scoped ENNReal

/-- Volume on arbitrary sets of reals is Lebesgue outer length. -/
theorem countable_and_union (S : Set ℝ) (hS : S.Countable) (A : ℕ → Set ℝ) :
    volume S = 0 ∧ volume (⋃ n, A n) ≤ ∑' n, volume (A n) := by
  refine ⟨?_,measure_iUnion_le A⟩
  let := hS.to_subtype
  have eq : S = ⋃ x : S, ({x.val} : Set ℝ) := by ext; simp
  exact nonpos_iff_eq_zero.mp (calc
    volume S = volume (⋃ x : S, ({x.val} : Set ℝ)) := congrArg volume eq
    _ ≤ ∑' x : S, volume ({x.val} : Set ℝ) := measure_iUnion_le _
    _ = 0 := by simp)

theorem half_line (c : ℝ) (T : Set ℝ) :
    volume T = volume (T ∩ Iio c) + volume (T \ Iio c) :=
  (measure_inter_add_sdiff T measurableSet_Iio).symm

theorem open_approximation (A : Set ℝ) (finite : volume A ≠ ∞)
    (cut : ∀ T : Set ℝ, volume T = volume (T ∩ A) + volume (T \ A))
    (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ O : Set ℝ, A ⊆ O ∧ IsOpen O ∧ volume (O \ A) < ε := by
  obtain ⟨O,hAO,hO,lt⟩ := A.exists_isOpen_lt_add finite he.ne'
  rw [cut O, inter_eq_right.mpr hAO] at lt
  exact ⟨O,hAO,hO, (ENNReal.add_lt_add_iff_left finite).mp lt⟩

end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Outer
