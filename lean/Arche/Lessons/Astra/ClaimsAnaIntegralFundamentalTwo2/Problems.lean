import Mathlib
namespace Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo2.Problems
open MeasureTheory Set Real Filter Topology
noncomputable section

open intervalIntegral

private lemma bracket (x : ℝ) (hx : 0 < x) :
    2 * √(x+1) - 2 * √x < 1 / √x ∧
    1 / √(x+1) < 2 * √(x+1) - 2 * √x := by
  have hp : 0 < √x := by positivity
  have hq : 0 < √(x+1) := by positivity
  have d := sq_pos_of_ne_zero (sub_ne_zero.mpr
    (Real.sqrt_lt_sqrt hx.le (show x < x+1 by linarith)).ne)
  rw [lt_div_iff₀ hp, div_lt_iff₀ hq]
  constructor <;> nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt (show 0 ≤ x+1 by linarith)]

theorem roots :
    let S := ∑ i ∈ Finset.range 100, 1 / √((i:ℝ)+1)
    18 < S ∧ S < 19 := by
  let S (n : ℕ) := ∑ i ∈ Finset.range n, 1 / √((i:ℝ)+1)
  have step (n : ℕ) : S (n+1) = S n + 1 / √((n:ℝ)+1) := Finset.sum_range_succ _ _
  have aux (n : ℕ) :
      2 * √((n:ℝ)+1+1) - 2 < S (n+1) ∧ S (n+1) ≤ 2 * √((n:ℝ)+1) - 1 := by
    induction n with
    | zero =>
      have h := (bracket 1 zero_lt_one).1
      norm_num [S] at *
      exact h
    | succ n ih =>
      rw [step (n+1)]
      push_cast
      constructor
      · linarith [(bracket ((n:ℝ)+1+1) (by positivity)).1]
      · linarith [(bracket ((n:ℝ)+1) (by positivity)).2]
  change 18 < S 100 ∧ S 100 < 19
  have l := (aux 99).1
  have r := (aux 98).2
  have u := (bracket 99 (by norm_num)).2
  have e : √(100:ℝ) = 10 := by norm_num
  have g := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 100) (by norm_num : (100:ℝ) < 101)
  norm_num at l r u g
  constructor
  · linarith
  · rw [step 99]
    norm_num
    linarith

#check intervalIntegral.integral_const_mul
#check intervalIntegral.integral_id
#check intervalIntegral.integral_sub
#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_mono_interval
#check intervalIntegral.integral_const
#check ContinuousOn.intervalIntegrable_of_Icc

end
end Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo2.Problems
