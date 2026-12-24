import Mathlib

namespace Arche.Lessons.GammaFunction.LargestBall
open Real Filter Topology
noncomputable section

-- Use the cited unit-ball formula throughout.
def V (n : ℕ) := √π ^ n / Gamma ((n : ℝ) / 2 + 1)

lemma pos (n : ℕ) : 0 < V n :=
  div_pos (by positivity) (Gamma_pos_of_pos (by positivity))

lemma step (n : ℕ) : V (n+2) = 2 * π / ((n : ℝ)+2) * V n := by
  unfold V
  rw [Nat.cast_add, Nat.cast_two, show ((n : ℝ)+2)/2 = n/2+1 by ring,
    Gamma_add_one (by positivity), pow_add, sq_sqrt pi_pos.le]
  have h := (Gamma_pos_of_pos (show 0 < (n : ℝ)/2+1 by positivity)).ne'
  field_simp

lemma up (n : ℕ) (hn : n ≤ 4) : V n < V (n+2) := by
  rw [step]
  apply lt_mul_of_one_lt_left (pos n)
  rw [lt_div_iff₀ (by positivity)]
  have : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  linarith [pi_gt_d2]

lemma down (n : ℕ) (hn : 5 ≤ n) : V (n+2) < V n := by
  rw [step]
  apply mul_lt_of_lt_one_left (pos n)
  rw [div_lt_iff₀ (by positivity)]
  have : (5 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [pi_lt_d2]

lemma peaks : V 6 < V 5 := by
  have one : V 1 = 2 := by
    unfold V
    rw [Nat.cast_one, Gamma_add_one (by norm_num), Gamma_one_half_eq, pow_one]
    field_simp
  have two : V 2 = π := by
    unfold V
    rw [sq_sqrt pi_pos.le, Nat.cast_two, div_self (by norm_num), Gamma_add_one one_ne_zero,
      Gamma_one]
    norm_num
  have five : V 5 = 8 * π^2 / 15 := by
    rw [step 3, step 1, one]
    push_cast
    ring
  have six : V 6 = π^3/6 := by
    rw [step 4, step 2, two]
    push_cast
    ring
  rw [five, six]
  apply lt_trans (b := (5.2 : ℝ))
  · grw [pi_lt_d4]; norm_num
  · nlinarith [pi_gt_d2, sq_nonneg (π - 3.14)]

lemma maximum (n : ℕ) (hn : 1 ≤ n) (hne : n ≠ 5) : V n < V 5 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 6
    · have a := up 1 (by decide)
      have b := up 2 (by decide)
      have c := up 3 (by decide)
      have d := up 4 (by decide)
      have e := peaks
      interval_cases n <;> first | omega | exact a.trans c | exact b.trans (d.trans e) | exact d.trans e
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
    apply (down m (by omega)).trans_le
    by_cases hm : m = 5
    · exact le_of_eq (congrArg V hm)
    exact (ih m (by omega) (by omega) hm).le

lemma halve (n : ℕ) (hn : 11 ≤ n) : V (n+2) ≤ 1/2 * V n := by
  rw [step]
  apply mul_le_mul_of_nonneg_right _ (pos n).le
  rw [div_le_iff₀ (by positivity)]
  have : (11 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [pi_lt_d2]

lemma tail (k n : ℕ) (hn : 11 + 2*k ≤ n) : V n ≤ (1/2)^k * V 5 := by
  induction k generalizing n with
  | zero => simpa using (maximum n (by omega) (by omega)).le
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    rw [pow_succ', mul_assoc]
    exact (halve m (by omega)).trans (mul_le_mul_of_nonneg_left (ih m (by omega)) (by norm_num))

/-- x.ana.gamma.largest-ball.solution. Unique maximum and limit by two-step ratios. -/
theorem largest : (∀ n, 1 ≤ n → n ≠ 5 → V n < V 5) ∧ Tendsto V atTop (𝓝 0) := by
  refine ⟨maximum, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (V 5)
  rw [zero_mul] at h
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (11+2*k)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (pos n)]
  exact (tail k n hn).trans_lt hk

open MeasureTheory

def volumeAt (n : ℕ) := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

lemma volumeFormula (n : ℕ) (hn : 1 ≤ n) : volumeAt n = V n := by
  let : NeZero n := ⟨by omega⟩
  have hp := Gamma_pos_of_pos (show 0 < (n:ℝ)/2+1 by positivity)
  rw [volumeAt, measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- x.ana.gamma.largest-ball.solution. Transfer the ratio argument to Lebesgue volume. -/
theorem largestVolume :
    (∀ n, 1 ≤ n → n ≠ 5 → volumeAt n < volumeAt 5) ∧ Tendsto volumeAt atTop (𝓝 0) := by
  constructor
  · intro n hn hne
    rw [volumeFormula n hn, volumeFormula 5 (by decide)]
    exact largest.1 n hn hne
  · exact largest.2.congr' ((eventually_ge_atTop 1).mono fun n hn => (volumeFormula n hn).symm)

end
end Arche.Lessons.GammaFunction.LargestBall
