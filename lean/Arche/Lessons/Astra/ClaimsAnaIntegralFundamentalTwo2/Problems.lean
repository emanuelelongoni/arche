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

set_option maxRecDepth 6000 in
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


set_option maxHeartbeats 600000 in
theorem poincare (F g : ℝ → ℝ) (h0 : F 0 = 0)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt F (g x) (Icc 0 1) x)
    (hg : ContinuousOn g (Icc 0 1)) :
    (∫ x in (0:ℝ)..1, F x ^ 2) ≤ 1/2 * ∫ x in (0:ℝ)..1, g x ^ 2 := by
  have hf : ContinuousOn F (Icc 0 1) := fun x hx => (hd x hx).continuousWithinAt
  let E := ∫ x in (0:ℝ)..1, g x ^ 2
  have main (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : F x ^ 2 ≤ x * E := by
    rcases hx.1.eq_or_lt with h|hp
    · rw [← h,h0]; simp
    have sub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
    have ig : IntervalIntegrable g volume 0 x := (hg.mono sub).intervalIntegrable_of_Icc hp.le
    have iq : IntervalIntegrable (fun t => g t ^ 2) volume 0 x :=
      ((hg.mono sub).pow 2).intervalIntegrable_of_Icc hp.le
    have eq : (∫ t in (0:ℝ)..x, g t) = F x := by
      rw [integral_eq_sub_of_hasDerivAt_of_le hp.le (hf.mono sub) _ ig,h0,sub_zero]
      intro t ht
      exact (hd t (sub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))
    have en : (∫ t in (0:ℝ)..x, g t ^ 2) ≤ E :=
      integral_mono_interval le_rfl hp.le hx.2 (Eventually.of_forall fun t => sq_nonneg (g t))
        ((hg.pow 2).intervalIntegrable_of_Icc zero_le_one)
    let c := F x / x
    have H := integral_mono_on hp.le ((ig.const_mul (2*c)).sub
      (intervalIntegrable_const (c := c^2))) iq
      (fun t _ => by nlinarith [sq_nonneg (g t - c)])
    rw [integral_sub (ig.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, eq, sub_zero, smul_eq_mul] at H
    have hh : 2*c*F x - x*c^2 = F x^2 / x := by
      dsimp [c]; field_simp; ring
    rw [hh] at H
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (H.trans en)
  have H := integral_mono_on (f := fun x : ℝ => F x ^ 2) (g := fun x : ℝ => x * E) zero_le_one ((hf.pow 2).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one) ((show Continuous (fun x : ℝ => x * E) by fun_prop).intervalIntegrable 0 1) main
  change (∫ t in (0:ℝ)..1, F t ^ 2) ≤ ∫ t in (0:ℝ)..1, t * E at H
  rw [intervalIntegral.integral_mul_const, integral_id] at H
  norm_num only [one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero] at H
  exact H

end
end Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo2.Problems
