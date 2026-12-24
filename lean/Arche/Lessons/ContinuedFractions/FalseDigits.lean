import Arche.Lessons.ContinuedFractions.EverySequence

namespace Arche.Lessons.ContinuedFractions.FalseDigits

open Filter Topology Finset
open Arche.Lessons.Approximation.ContinuedFraction

noncomputable section

/-- The average `(a_1 + ... + a_n)/n` of the partial quotients. -/
def average (x : ℝ) (n : ℕ) : ℝ := (∑ i ∈ range n, (a x (i+1) : ℝ)) / n

/-! The digits. -/

/-- `Nat.log 2 k` is the exponent of the largest power of two that is at most k. -/
def s (k : ℕ) : ℤ := if k = 0 then 0 else if Even (Nat.log 2 k) then 1 else 2

lemma s_pos (k : ℕ) : 1 ≤ s (k+1) := by
  unfold s
  rw [ite_eq_right (by omega)]
  split_ifs <;> norm_num

/-! Two averages. -/

/-- The number of ones among the first n digits. -/
def ones (n : ℕ) : ℕ := ((range n).filter fun i => s (i+1) = 1).card

lemma one_iff (k : ℕ) : s (k+1) = 1 ↔ Even (Nat.log 2 (k+1)) := by
  unfold s
  rw [ite_eq_right (by omega)]
  split_ifs with h <;> simp [h]

/-- The digits that are not ones are twos. -/
lemma total (n : ℕ) : ∑ i ∈ range n, (s (i+1) : ℝ) = 2*n - ones n := by
  have e (i : ℕ) : (s (i+1) : ℝ) = 2 - if s (i+1) = 1 then 1 else 0 := by
    unfold s
    rw [ite_eq_right (by omega)]
    split_ifs <;> norm_num at *
  simp_rw [e, sum_sub_distrib, ones, card_filter]
  push_cast
  simp [mul_comm]

/-- The block with the number i has the length `2^i`. -/
lemma block (i : ℕ) :
    ones (2^(i+1)-1) = ones (2^i-1) + if Even i then 2^i else 0 := by
  have p : 0 < 2^i := by positivity
  unfold ones
  simp_rw [card_filter]
  rw [show 2^(i+1)-1 = (2^i-1)+2^i by rw [pow_succ]; omega, sum_range_add]
  congr 1
  have c : ∀ x ∈ range (2^i), (if s (2^i-1+x+1) = 1 then 1 else 0) = if Even i then 1 else 0 := by
    intro x hx
    have hx := mem_range.mp hx
    have l : Nat.log 2 (2^i-1+x+1) = i :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    simp only [one_iff, l]
  rw [sum_congr rfl c]
  simp

lemma count (j : ℕ) : 3 * ones (2^(2*j+1)-1) + 1 = 4^(j+1) ∧
    3 * ones (2^(2*j+2)-1) + 1 = 4^(j+1) := by
  have same (j : ℕ) : ones (2^(2*j+2)-1) = ones (2^(2*j+1)-1) := by
    rw [block (2*j+1), ite_eq_right (by simp), add_zero]
  have main (j : ℕ) : 3 * ones (2^(2*j+1)-1) + 1 = 4^(j+1) := by
    induction j with
    | zero => rw [block]; simp [ones]
    | succ j ih =>
      rw [block, ite_eq_left (even_two_mul _), show 2*(j+1) = 2*j+2 by ring, same]
      have : 2^(2*j+2) = 4^(j+1) := by rw [show 2*j+2 = 2*(j+1) by ring, pow_mul]; norm_num
      rw [this, pow_succ 4 (j+1)]
      omega
  exact ⟨main j, by rw [same]; exact main j⟩

variable {x : ℝ} (hx : ∀ k, a x k = s k)
include hx

lemma average_eq (n : ℕ) (hn : 0 < n) : average x n = 2 - ones n / n := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  unfold average
  simp_rw [hx]
  rw [total]
  field_simp

/-- After a block of ones. -/
lemma first_exact (j : ℕ) :
    average x (2^(2*j+1)-1) = 4/3 - 1/3 * (1 / (2*4^j-1)) := by
  have y : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  have e : (2:ℕ)^(2*j+1) = 2*4^j := by rw [pow_succ, pow_mul]; norm_num [mul_comm]
  have n0 : 1 ≤ 4^j := Nat.one_le_pow _ _ (by norm_num)
  have n : ((2^(2*j+1)-1 : ℕ) : ℝ) = 2*4^j-1 := by
    rw [e, Nat.cast_sub (by omega)]; push_cast; ring
  have c : 3 * (ones (2^(2*j+1)-1) : ℝ) + 1 = 4*4^j := by
    have := congrArg (Nat.cast : ℕ → ℝ) ((count j).1.trans (pow_succ' 4 j))
    push_cast at this
    exact this
  rw [average_eq hx _ (by rw [e]; omega), n]
  have d : (2*4^j-1 : ℝ) ≠ 0 := by linarith
  field_simp
  linarith

/-- After a block of twos the average is exactly 5/3. -/
lemma second_exact (j : ℕ) : average x (2^(2*j+2)-1) = 5/3 := by
  have y : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  have e : (2:ℕ)^(2*j+2) = 4*4^j := by rw [pow_add, pow_mul]; norm_num [mul_comm]
  have n0 : 1 ≤ 4^j := Nat.one_le_pow _ _ (by norm_num)
  have n : ((2^(2*j+2)-1 : ℕ) : ℝ) = 4*4^j-1 := by
    rw [e, Nat.cast_sub (by omega)]; push_cast; ring
  have c : 3 * (ones (2^(2*j+2)-1) : ℝ) + 1 = 4*4^j := by
    have := congrArg (Nat.cast : ℕ → ℝ) ((count j).2.trans (pow_succ' 4 j))
    push_cast at this
    exact this
  rw [average_eq hx _ (by rw [e]; omega), n]
  have d : (4*4^j-1 : ℝ) ≠ 0 := by linarith
  field_simp
  linarith

lemma first_limit : Tendsto (fun j : ℕ => average x (2^(2*j+1)-1)) atTop (𝓝 (4/3)) := by
  simp_rw [first_exact hx]
  have t : Tendsto (fun j : ℕ => (2*4^j-1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).const_mul_atTop two_pos)
  have l := (tendsto_const_nhds (x := (4/3:ℝ))).sub ((t.const_div_atTop 1).const_mul (1/3))
  rwa [mul_zero, sub_zero] at l

lemma second_limit : Tendsto (fun j : ℕ => average x (2^(2*j+2)-1)) atTop (𝓝 (5/3)) := by
  simp_rw [second_exact hx]
  exact tendsto_const_nhds

lemma bounded (n : ℕ) : average x n ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [average]
  · rw [average_eq hx n hn]
    linarith [show (0:ℝ) ≤ ones n / n by positivity]

omit hx in
lemma indices (c : ℕ) : Tendsto (fun j : ℕ => 2^(2*j+c+1)-1) atTop atTop :=
  tendsto_atTop_mono (fun j => by
    have : 2*j+c+1 < 2^(2*j+c+1) := Nat.lt_two_pow_self
    show j ≤ _
    omega) tendsto_id

omit hx in
/-- nt.continued-fractions.false-digits.witness. The number with the digits 0 and then blocks
of ones and twos of the lengths 1, 2, 4, ...: its averages are bounded by 2 and tend to 4/3 and
5/3 along two sequences, so they have no finite limit and do not tend to infinity. -/
theorem falseDigits :
    (∃ x : ℝ, Irrational x ∧ a x 0 = 0 ∧
      (∀ k, 1 ≤ k → a x k = if Even (Nat.log 2 k) then 1 else 2) ∧
      Tendsto (fun j : ℕ => average x (2^(2*j+1)-1)) atTop (𝓝 (4/3)) ∧
      Tendsto (fun j : ℕ => average x (2^(2*j+2)-1)) atTop (𝓝 (5/3)) ∧
      (∀ n, average x n ≤ 2) ∧
      (¬ ∃ L, Tendsto (average x) atTop (𝓝 L)) ∧ ¬ Tendsto (average x) atTop atTop) ∧
    ¬ ∀ x : ℝ, Irrational x →
      (∃ L, Tendsto (average x) atTop (𝓝 L)) ∨ Tendsto (average x) atTop atTop := by
  obtain ⟨x, ⟨_, I⟩, d, _⟩ := EverySequence.everySequence s_pos
  have no : ¬ ∃ L, Tendsto (average x) atTop (𝓝 L) := by
    rintro ⟨L, h⟩
    have l1 := tendsto_nhds_unique (first_limit d) (h.comp (indices 0))
    have l2 := tendsto_nhds_unique (second_limit d) (h.comp (indices 1))
    norm_num [← l1] at l2
  have inf : ¬ Tendsto (average x) atTop atTop := by
    intro h
    obtain ⟨n, hn⟩ := (h.eventually_gt_atTop 2).exists
    exact hn.not_ge (bounded d n)
  refine ⟨⟨x, I, d 0, fun k hk => ?_, first_limit d, second_limit d, bounded d, no, inf⟩,
    fun h => (h x I).elim no inf⟩
  rw [d, s, ite_eq_right (by omega)]

end
end Arche.Lessons.ContinuedFractions.FalseDigits
