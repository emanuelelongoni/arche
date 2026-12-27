import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaNearCompletionTheHorizon1.Cosine

open Filter Topology

/-- Only indices starting at one are used. -/
noncomputable def f (n : ℕ) : ℝ := (1 + Real.cos (Real.pi * Real.logb 2 n)) / 2

lemma doubling (n : ℕ) (hn : 1 ≤ n) : f (2*n) = 1 - f n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold f
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul two_ne_zero hn',
    Real.logb_self_eq_one one_lt_two, add_comm (1:ℝ) (Real.logb _ _), mul_add, mul_one,
    Real.cos_add_pi]
  ring

lemma powers (k : ℕ) : f (2^k) ∈ ({0, 1} : Set ℝ) := by
  induction k with
  | zero => norm_num [f]
  | succ k ih =>
    rw [pow_succ', doubling _ (Nat.one_le_pow _ _ (by decide))]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    rcases ih with h | h <;> simp [h]

lemma diverges : ¬ ∃ l : ℝ, Tendsto f atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  have h : Tendsto (fun k : ℕ => f (2^k)) atTop (𝓝 l) :=
    hl.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have shifted : Tendsto (fun k : ℕ => 1 - f (2^k)) atTop (𝓝 l) := by
    apply (h.comp (tendsto_add_atTop_nat 1)).congr'
    exact Eventually.of_forall fun k => by
      change f (2^(k+1)) = _
      rw [pow_succ', doubling _ (Nat.one_le_pow _ _ (by decide))]
  have he := tendsto_nhds_unique shifted (h.const_sub 1)
  have hc : IsClosed ({0,1} : Set ℝ) := Set.Finite.isClosed (by simp)
  have hm := hc.mem_of_tendsto h (Eventually.of_forall powers)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm <;> linarith

/-- The gap between consecutive angles shrinks because the ratio of
consecutive indices tends to one. Cosine is 1-Lipschitz. -/
lemma differences : Tendsto (fun n : ℕ => f (n+1) - f n) atTop (𝓝 0) := by
  have ratio : Tendsto (fun n : ℕ => ((n:ℝ)+1) / n) atTop (𝓝 1) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_div, div_self (by positivity : (n:ℝ) ≠ 0)]
  have angle := (ratio.logb (b := 2) one_ne_zero).const_mul Real.pi
  rw [Real.logb_one, mul_zero] at angle
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ ?_
    (g := fun n : ℕ => |Real.pi * Real.logb 2 (((n:ℝ)+1) / n)| / 2)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.logb_div (by positivity) (by positivity), mul_sub]
    unfold f
    rw [Function.comp_apply, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (two_pos : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_sub_cos_le _ _) (by norm_num)
  · simpa using angle.abs.div_const 2

theorem example_claim :
    (¬ ∃ l : ℝ, Tendsto f atTop (𝓝 l)) ∧
    Tendsto (fun n : ℕ => f (n+1) - f n) atTop (𝓝 0) ∧
    (∀ n : ℕ, 1 ≤ n → f (2*n) = 1 - f n) ∧
    (∀ k : ℕ, f (2^k) ∈ ({0,1} : Set ℝ)) :=
  ⟨diverges, differences, doubling, powers⟩

end Arche.Lessons.Astra.ClaimsDevAnaNearCompletionTheHorizon1.Cosine
