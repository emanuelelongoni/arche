import Arche.Developments.CoinsAndDebts.Claim6

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting2.Average

private theorem finiteSecond : (∑' n : ℕ, ENNReal.ofReal ((n + 1) / 2 ^ (n + 1))) = 2 := by
  have h := Arche.Developments.CoinsAndDebts.Claim6.by_columns
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable, h.tsum_eq]
  norm_num

private theorem finiteFourth :
    (∑' n : ℕ, ENNReal.ofReal (2 ^ (n + 1) * (2 / 3 ^ (n + 1)))) = 4 := by
  have term (n : ℕ) : (2 : ℝ) ^ (n + 1) * (2 / 3 ^ (n + 1)) = (4 / 3) * (2 / 3) ^ n := by
    rw [pow_succ (2 : ℝ), pow_succ (3 : ℝ), div_pow]
    ring
  simp_rw [term]
  have sum : HasSum (fun n : ℕ => (4 / 3 : ℝ) * (2 / 3) ^ n) 4 := by
    convert (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (2 / 3 : ℝ) < 1 by norm_num)).mul_left (4 / 3) using 1; norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) sum.summable, sum.tsum_eq]
  norm_num

/-- In each option the positive integer parameter is indexed as `n + 1`.
The two laws used in the five options both have total mass one. -/
theorem whichAverage :
    (∑' n : ℕ, ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1))) = 1 ∧
    (∑' n : ℕ, ENNReal.ofReal (2 / (3 : ℝ) ^ (n + 1))) = 1 ∧
    (∑' n : ℕ, ENNReal.ofReal (2 ^ (n + 1) * (1 / 2 ^ (n + 1)))) = ∞ ∧
    (∑' n : ℕ, ENNReal.ofReal ((n + 1) / 2 ^ (n + 1))) = 2 ∧
    (∑' n : ℕ, ENNReal.ofReal (4 ^ (n + 1) * (1 / 2 ^ (n + 1)))) = ∞ ∧
    (∑' n : ℕ, ENNReal.ofReal (2 ^ (n + 1) * (2 / 3 ^ (n + 1)))) = 4 ∧
    (∑' n : ℕ, ENNReal.ofReal (3 ^ (n + 1) * (2 / 3 ^ (n + 1)))) = ∞ := by
  have mass (b : ℝ) (hb : 1 < b) :
      (∑' n : ℕ, ENNReal.ofReal ((b - 1) / b ^ (n + 1))) = 1 := by
    have pos : 0 < b := by linarith
    have small : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
    have term (n : ℕ) : (b - 1) / b ^ (n + 1) = ((b - 1) / b) * b⁻¹ ^ n := by
      rw [pow_succ, inv_pow]
      ring
    simp_rw [term]
    have sum : HasSum (fun n : ℕ => ((b - 1) / b) * b⁻¹ ^ n) 1 := by
      convert (hasSum_geometric_of_lt_one (by positivity) small).mul_left ((b - 1) / b) using 1
      field_simp
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) sum.summable, sum.tsum_eq]
    norm_num
  refine ⟨by simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using mass 2 (by norm_num),
    by simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using mass 3 (by norm_num),
    ?_, finiteSecond, ?_, finiteFourth, ?_⟩
  · have term (n : ℕ) : (2 : ℝ) ^ (n + 1) * (1 / 2 ^ (n + 1)) = 1 := by field_simp
    simpa only [term, ENNReal.ofReal_one] using
      ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) one_ne_zero
  · rw [← top_le_iff, ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) one_ne_zero]
    apply tsum_le_tsum
    intro n
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · have term (n : ℕ) : (3 : ℝ) ^ (n + 1) * (2 / 3 ^ (n + 1)) = 2 := by field_simp
    rw [show (fun n : ℕ => ENNReal.ofReal (3 ^ (n + 1) * (2 / 3 ^ (n + 1)))) =
        fun _ => ENNReal.ofReal 2 from funext fun n => congrArg ENNReal.ofReal (term n)]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)

private theorem count_by_tails (count : ℕ∞) :
    (∑' n : ℕ, ({n | (n : ℕ∞) < count} : Set ℕ).indicator 1 n) = count.toENNReal := by
  rw [← tsum_subtype]
  change (∑' _ : {n : ℕ // (n : ℕ∞) < count}, (1 : ℝ≥0∞)) = count.toENNReal
  refine (ENNReal.tsum_set_one {n : ℕ | (n : ℕ∞) < count}).trans ?_
  induction count using ENat.recTopCoe with
  | top => simp
  | coe k => simpa only [ENat.natCast_lt_natCast] using
      congrArg ENat.toENNReal (Set.Nat.encard_range k)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The event of reaching meeting `n + 1` is the event that the total is larger
than `n`. The next-meeting conditional probability gives the tail recurrence. -/
theorem howManyMeetings (P : Measure Ω) [IsProbabilityMeasure P]
    (count : Ω → ℕ∞) (reachedMeasurable : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) < count ω})
    (start : ∀ ω, 0 < count ω)
    (next : ∀ n : ℕ, P {ω | ((n + 1 : ℕ) : ℕ∞) < count ω} =
      (4 / 5) * P {ω | (n : ℕ∞) < count ω}) :
    (∀ n : ℕ, P {ω | (n : ℕ∞) < count ω} = (4 / 5 : ℝ≥0∞) ^ n) ∧
    (∫⁻ ω, (count ω).toENNReal ∂P) = 5 := by
  let reached (n : ℕ) := {ω | (n : ℕ∞) < count ω}
  have startEvent : reached 0 = Set.univ := Set.eq_univ_of_forall (fun ω => start ω)
  have chances (n : ℕ) : P (reached n) = (4 / 5 : ℝ≥0∞) ^ n := by
    induction n with
    | zero => simp [startEvent]
    | succ n ih =>
      rw [show P (reached (n + 1)) = (4 / 5) * P (reached n) from next n, ih, pow_succ']
  have cast (n : ℕ) : (4 / 5 : ℝ≥0∞) ^ n = ENNReal.ofReal ((4 / 5 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have count_eq (ω : Ω) : (count ω).toENNReal = ∑' n, (reached n).indicator 1 ω := by
    rw [← count_by_tails (count ω)]
    exact tsum_congr fun n => rfl
  refine ⟨chances, ?_⟩
  simp_rw [count_eq]
  rw [lintegral_tsum fun n => (measurable_one.indicator (reachedMeasurable n)).aemeasurable]
  have term (n : ℕ) : (∫⁻ ω, (reached n).indicator 1 ω ∂P) =
      ENNReal.ofReal ((4 / 5 : ℝ) ^ n) := by
    rw [lintegral_indicator_one (show MeasurableSet (reached n) from reachedMeasurable n), chances, cast]
  rw [tsum_congr term]
  have geom := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    (show (4 / 5 : ℝ) < 1 by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) geom.summable, geom.tsum_eq]
  norm_num

end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting2.Average
