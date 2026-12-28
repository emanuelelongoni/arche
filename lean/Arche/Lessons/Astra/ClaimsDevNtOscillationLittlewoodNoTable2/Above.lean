import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable2.Above

open Real Filter Topology

/-- Multiply n + m√2 by 3 + 2√2. The norm stays −1 and both entries stay odd. -/
private lemma pell (k : ℕ) :
    ∃ m n : ℕ, k < m ∧ Odd m ∧ Odd n ∧ n ^ 2 + 1 = 2 * m ^ 2 := by
  induction k with
  | zero => exact ⟨1, 1, by decide, odd_one, odd_one, by decide⟩
  | succ k ih =>
    obtain ⟨m, n, h, hm, hn, e⟩ := ih
    refine ⟨3*m + 2*n, 4*m + 3*n, by omega, ?_, ?_, ?_⟩
    · obtain ⟨j,hj⟩ := hm
      exact ⟨3*j + n + 1, by omega⟩
    · obtain ⟨j,hj⟩ := hn
      exact ⟨2*m + 3*j + 1, by omega⟩
    · linarith

def Approach : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ m n : ℕ,
    Odd m ∧ Odd n ∧ R < m ∧ R < (m : ℝ) * π ∧ |√2 * m - n| < ε ∧
    cos (m * π) = -1 ∧ |cos (√2 * (m * π)) - (-1)| < ε

private theorem approach : Approach := by
  intro R ε he
  obtain ⟨k, hk⟩ := exists_nat_gt (max R (π / ε))
  obtain ⟨m, n, h, hm, hn, eq⟩ := pell k
  have large := hk.trans (show (k : ℝ) < m by exact_mod_cast h)
  obtain ⟨hR, hπ⟩ := max_lt_iff.mp large
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  have pi : 1 < π := by linarith [Real.pi_gt_three]
  have sq : 1 < √2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
  have big : (m : ℝ) < √2 * m + n := by nlinarith
  have pos : 0 < √2 * m + n := hm0.trans big
  have id : (√2 * m - n) * (√2 * m + n) = 1 := by
    have e : (n : ℝ)^2 + 1 = 2 * (m : ℝ)^2 := by exact_mod_cast eq
    rw [mul_comm, ← sq_sub_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have small : |√2 * m - n| * π < ε := by
    apply (mul_lt_mul_iff_left₀ pos).mp
    rw [mul_right_comm, ← abs_of_pos pos, ← abs_mul, id, abs_one, one_mul, abs_of_pos pos]
    exact (div_lt_iff₀ he).mp hπ |>.trans_le (by nlinarith)
  refine ⟨m, n, hm, hn, hR, by nlinarith, ?_, by rw [Real.cos_nat_mul_pi, hm.neg_one_pow], ?_⟩
  · exact lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) pi.le) small
  · have cn : cos (n * π) = -1 := by rw [Real.cos_nat_mul_pi, hn.neg_one_pow]
    rw [← cn]
    refine (Real.abs_cos_sub_cos_le _ _).trans_lt ?_
    rwa [← mul_assoc, ← sub_mul, abs_mul, abs_of_pos Real.pi_pos]

def Stays (c : ℝ) : Prop :=
  ∀ᶠ u : ℝ in atTop, 0 ≤ c + cos u + cos (√2 * u)

private theorem threshold (c : ℝ) : Stays c ↔ 2 ≤ c := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := eventually_atTop.1 h
    by_contra! hlt
    obtain ⟨m, _, _, _, _, hlarge, _, hcos, hnear⟩ := approach R (2-c) (by linarith)
    linarith [(abs_lt.mp hnear).2, hR _ hlarge.le]
  · intro h
    exact Eventually.of_forall fun u => by linarith [neg_one_le_cos u, neg_one_le_cos (√2 * u)]

private theorem average :
    Tendsto (fun T : ℝ => (∫ u in (0 : ℝ)..T, cos u + cos (√2 * u)) / T)
      atTop (𝓝 0) := by
  have pos : 0 < √2 := by positivity
  refine squeeze_zero_norm' ?_ (tendsto_id.const_div_atTop (1 + (√2)⁻¹ : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  have cont : Continuous (fun u : ℝ => cos (√2 * u)) := by fun_prop
  rw [intervalIntegral.integral_add (continuous_cos.intervalIntegrable _ _)
        (cont.intervalIntegrable _ _),
      intervalIntegral.integral_comp_mul_left cos pos.ne', integral_cos, integral_cos,
      smul_eq_mul, mul_zero, sin_zero, sub_zero, sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  apply (abs_add_le _ _).trans
  refine add_le_add (abs_sin_le_one _) ?_
  rw [abs_mul, abs_of_pos (inv_pos.mpr pos)]
  exact mul_le_of_le_one_right (inv_pos.mpr pos).le (abs_sin_le_one _)

/-- The four choices in order, the exact threshold, simultaneous
odd approximations and the limiting mean of the unshifted sum. -/
theorem certificate :
    Stays 2 ∧ ¬Stays 1 ∧ ¬Stays 0 ∧ ¬Stays (3/2) ∧
    (∀ c : ℝ, Stays c ↔ 2 ≤ c) ∧ Approach ∧
    Tendsto (fun T : ℝ => (∫ u in (0 : ℝ)..T, cos u + cos (√2 * u)) / T)
      atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_, ?_, threshold, approach, average⟩ <;> norm_num [threshold]

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable2.Above
