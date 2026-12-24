import Arche.Lessons.ContinuedFractions.Pairs

namespace Arche.Lessons.ContinuedFractions.Hurwitz
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions.Comparison
open Arche.Lessons.ContinuedFractions.Error
open Arche.Lessons.ContinuedFractions.Pairs
noncomputable section

/-- The convergent `p_k/q_k` satisfies the inequality of Hurwitz. -/
def Good (x : ℝ) (k : ℕ) : Prop :=
  |x - (p x (k+1):ℝ)/q x (k+1)| < 1/(√5 * (q x (k+1):ℝ)^2)

lemma golden_irrational : Irrational ((√5 + 1)/2) := by
  have i : Irrational √5 := by simpa using Nat.prime_five.irrational_sqrt
  have := (i.add_ratCast 1).div_ratCast (q := 2) (by norm_num)
  simpa using this

lemma golden_irrational' : Irrational ((√5 - 1)/2) := by
  have := golden_irrational.sub_ratCast 1
  convert this using 1; push_cast; ring

variable {x : ℝ} (h : Irrational x)
include h

/-- Step 1. If neither `p_{k-1}/q_{k-1}` nor `p_k/q_k` satisfies the inequality, then
`β_k > (√5 - 1)/2`. Here `k = m + 1`. -/
lemma two_failures (m : ℕ) (f : ¬ Good x m) (g : ¬ Good x (m+1)) :
    (√5 - 1)/2 < beta x (m+1) := by
  have s5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have s0 : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have F := not_lt.mp (mt (good_iff h s0 m).mpr f)
  have G := not_lt.mp (mt (good_iff h s0 (m+1)).mpr g)
  have T : 0 < t x (m+2) := one_pos.trans (large h (m+1))
  have b := beta_pos h m
  -- the two sums contain the same digit
  have sum : 1 / t x (m+2) + 1 / beta x (m+1) ≤ √5 := by
    rw [beta_step h m]
    have := t_step x (m+1)
    linarith
  have ib : 0 < 1 / beta x (m+1) := by positivity
  have it : 0 < 1 / t x (m+2) := by positivity
  have prod : 1 ≤ (√5 - beta x (m+1)) * (√5 - 1 / beta x (m+1)) := by
    calc (1:ℝ) = t x (m+2) * (1 / t x (m+2)) := by field_simp
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) it.le (by linarith)
  have small : beta x (m+1) + 1 / beta x (m+1) ≤ √5 := by
    have E : (√5 - beta x (m+1)) * (√5 - 1 / beta x (m+1)) =
        6 - √5 * (beta x (m+1) + 1 / beta x (m+1)) := by
      have : beta x (m+1) * (1 / beta x (m+1)) = 1 := by field_simp
      linear_combination s5 + this
    rw [E] at prod
    nlinarith
  -- between the roots of `X² - √5 X + 1`
  have quad : (beta x (m+1) - (√5 - 1)/2) * (beta x (m+1) - (√5 + 1)/2) ≤ 0 := by
    have := mul_le_mul_of_nonneg_right small b.le
    rw [add_mul, div_mul_cancel₀ _ b.ne'] at this
    nlinarith
  have weak : (√5 - 1)/2 ≤ beta x (m+1) := by
    by_contra c
    nlinarith
  exact lt_of_le_of_ne weak (beta_ne golden_irrational' _).symm

/-- Step 2. One of three consecutive convergents satisfies the inequality; the first has the
number `m = k - 1`. -/
lemma one_of_three (m : ℕ) : Good x m ∨ Good x (m+1) ∨ Good x (m+2) := by
  by_contra no
  simp only [not_or] at no
  have b1 := two_failures h m no.1 no.2.1
  have b2 := two_failures h (m+1) no.2.1 no.2.2
  have s5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have s1 : 1 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have inv : 1 / beta x (m+2) < (√5 + 1)/2 := by
    rw [div_lt_iff₀ (beta_pos h (m+1))]
    nlinarith
  have d := beta_step h (m+1)
  have A : (1:ℝ) ≤ a x (m+2) := by exact_mod_cast Comparison.digit_pos h (m+1)
  change 1 / beta x (m+2) = a x (m+2) + beta x (m+1) at d
  linarith

omit h in
/-- nt.continued-fractions.hurwitz.proof. (a) For `k ≥ 1` one of the fractions with the numbers
`k - 1`, `k`, `k + 1` is good (`p_k/q_k` is `p x (k+1) / q x (k+1)`), and infinitely many fractions
are good. (b) For the golden ratio and `c > √5` only finitely many pairs are left. -/
theorem hurwitz :
    (∀ x : ℝ, Irrational x →
      (∀ k, 1 ≤ k → ∃ j, (j = k-1 ∨ j = k ∨ j = k+1) ∧
        |x - (p x (j+1):ℝ)/q x (j+1)| < 1/(√5 * (q x (j+1):ℝ)^2)) ∧
      {r : ℚ | |x - r| < 1/(√5 * (r.den:ℝ)^2)}.Infinite) ∧
    ∀ c : ℝ, √5 < c →
      {z : ℤ × ℤ | 1 ≤ z.2 ∧ |(1+√5)/2 - (z.1:ℝ)/z.2| < 1/(c * (z.2:ℝ)^2)}.Finite := by
  refine ⟨fun x h => ⟨?_, ?_⟩, fun c hc => ?_⟩
  · rintro (_ | m) hk
    · omega
    · rcases one_of_three h m with g | g | g
      · exact ⟨m, Or.inl rfl, g⟩
      · exact ⟨m+1, Or.inr (Or.inl rfl), g⟩
      · exact ⟨m+2, Or.inr (Or.inr rfl), g⟩
  · refine fractions_infinite h fun N => ?_
    rcases one_of_three h N with g | g | g
    · exact ⟨N, le_rfl, g⟩
    · exact ⟨N+1, by omega, g⟩
    · exact ⟨N+2, by omega, g⟩
  · -- Step 3, with the integer `p² - p q - q²`
    have s5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have i : Irrational ((1+√5)/2) := by rw [add_comm]; exact golden_irrational
    exact finite_pairs i 1 1 (by push_cast; linear_combination s5/4) (by push_cast; ring)
      (Real.sqrt_pos.mpr (by norm_num)) hc

end
end Arche.Lessons.ContinuedFractions.Hurwitz
