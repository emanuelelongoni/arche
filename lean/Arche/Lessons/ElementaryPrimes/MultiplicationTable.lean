import Mathlib
import Arche.Lessons.ElementaryPrimes.HardyRamanujan

/-! The multiplication table: x.nt.elementary-primes.multiplication-table.solution. -/

namespace Arche.Lessons.ElementaryPrimes.MultiplicationTable
open Finset Real Filter Topology
open HardyRamanujan (share share_Omega tendsto_L one_lt_log)
open scoped ArithmeticFunction.Omega
noncomputable section

/-- The number of different products `ab` with `1 ≤ a, b ≤ N`. -/
def A (N : ℕ) : ℕ := ((Icc 1 N ×ˢ Icc 1 N).image fun p => p.1 * p.2).card

/-- The numbers `a ≤ N` with unusually few prime factors. -/
def few (N : ℕ) : Finset ℕ := (Icc 1 N).filter fun a => (Ω a : ℝ) < 4 / 5 * log (log N)

/-- The products `ab` that come from no pair with an unusual factor. -/
def rest (N : ℕ) : Finset ℕ :=
  ((Icc 1 N ×ˢ Icc 1 N).image fun p => p.1 * p.2) \
    (((few N ×ˢ Icc 1 N) ∪ (Icc 1 N ×ˢ few N)).image fun p => p.1 * p.2)

/-- `E(N)/N` tends to `0`. -/
lemma few_tendsto : Tendsto (fun N : ℕ => ((few N).card : ℝ) / N) atTop (𝓝 0) := by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_)
    ((share_Omega (ε := 1 / 5) (by norm_num)).comp tendsto_natCast_atTop_atTop)
  simp only [Function.comp_apply, share, Nat.floor_natCast, few]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun a ha => ?_))
    (Nat.cast_nonneg N)
  obtain ⟨ha, h⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha, lt_abs.mpr (Or.inr ?_)⟩
  linarith

/-- Step 1. At most `2N·E(N)` products have an unusual factor. -/
lemma step_one (N : ℕ) :
    (((few N ×ˢ Icc 1 N) ∪ (Icc 1 N ×ˢ few N)).image fun p => p.1 * p.2).card ≤
      2 * N * (few N).card := by
  refine card_image_le.trans ((card_union_le _ _).trans (le_of_eq ?_))
  simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel]
  ring

/-- Step 2. All other products are among the numbers up to `N²` with unusually many prime
factors. -/
lemma step_two : Tendsto (fun N : ℕ => ((rest N).card : ℝ) / (N:ℝ) ^ 2) atTop (𝓝 0) := by
  have t : Tendsto (fun N : ℕ => (N:ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_
    ((share_Omega (ε := 1 / 2) (by norm_num)).comp t)
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_L.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (15 * log 2)] with N hN hL
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hl := one_lt_log hN'
  simp only [Function.comp_apply] at hL
  have e : log (log ((N:ℝ) ^ 2)) = log (log N) + log 2 := by
    rw [log_pow, Nat.cast_ofNat, log_mul two_ne_zero (by linarith), add_comm]
  simp only [Function.comp_apply, share, e]
  rw [show ⌊(N:ℝ) ^ 2⌋₊ = N ^ 2 by rw [← Nat.cast_pow, Nat.floor_natCast]]
  gcongr
  intro m hm
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hm
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h1
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  simp only at ha hb h2 ⊢
  have a1 := mem_Icc.mp ha
  have b1 := mem_Icc.mp hb
  have ha' : 4 / 5 * log (log N) ≤ Ω a := by
    by_contra h
    exact h2 (mem_image.mpr ⟨(a, b), mem_union_left _
      (mem_product.mpr ⟨mem_filter.mpr ⟨ha, not_le.mp h⟩, hb⟩), rfl⟩)
  have hb' : 4 / 5 * log (log N) ≤ Ω b := by
    by_contra h
    exact h2 (mem_image.mpr ⟨(a, b), mem_union_right _
      (mem_product.mpr ⟨ha, mem_filter.mpr ⟨hb, not_le.mp h⟩⟩), rfl⟩)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos a1.1 b1.1, ?_⟩, ?_⟩
  · rw [sq]
    exact Nat.mul_le_mul a1.2 b1.2
  · rw [ArithmeticFunction.cardFactors_mul (by omega) (by omega), Nat.cast_add, lt_abs]
    left
    linarith

/-- x.nt.elementary-primes.multiplication-table.solution. The example `A(3) = 6` and the limit. -/
theorem multiplication_table :
    ((Icc 1 3 ×ˢ Icc 1 3).image fun p : ℕ × ℕ => p.1 * p.2).card = 6 ∧
    Tendsto (fun N : ℕ =>
      (((Icc 1 N ×ˢ Icc 1 N).image fun p : ℕ × ℕ => p.1 * p.2).card : ℝ) / (N:ℝ) ^ 2)
        atTop (𝓝 0) := by
  refine ⟨by decide, ?_⟩
  have t : Tendsto (fun N : ℕ => 2 * (((few N).card : ℝ) / N) +
      ((rest N).card : ℝ) / (N:ℝ) ^ 2) atTop (𝓝 0) := by
    simpa using (few_tendsto.const_mul 2).add step_two
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ t
  filter_upwards [eventually_ge_atTop 1] with N hN
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have h : ((Icc 1 N ×ˢ Icc 1 N).image fun p : ℕ × ℕ => p.1 * p.2).card ≤
      2 * N * (few N).card + (rest N).card :=
    (card_le_card_sdiff_add_card (t := ((few N ×ˢ Icc 1 N) ∪ (Icc 1 N ×ˢ few N)).image
      fun p => p.1 * p.2)).trans (by have := step_one N; unfold rest; omega)
  have h' : (((Icc 1 N ×ˢ Icc 1 N).image fun p : ℕ × ℕ => p.1 * p.2).card : ℝ) ≤
      2 * N * (few N).card + (rest N).card := by exact_mod_cast h
  refine (div_le_div_of_nonneg_right h' (by positivity)).trans (le_of_eq ?_)
  field_simp

end
end Arche.Lessons.ElementaryPrimes.MultiplicationTable
