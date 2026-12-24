import Arche.Lessons.Learning.SauerShifting
import Mathlib.Analysis.Complex.Exponential

/-!
# The growth function is a power of two or small

`prob.learning.growth.proof`.
-/

namespace Arche.Lessons.Learning.Growth

open Finset Shatter

variable {X : Type*}

/-- Step 1, part (a): for infinite dimension the growth function is `2 ^ n`. -/
theorem growth_eq_two_pow {C : Set (Set X)} (h : DimInfinite C) (n : ℕ) : growth C n = 2 ^ n := by
  obtain ⟨S, hS, e⟩ := h.exists_card_eq n
  apply (growth_le_two_pow C n).antisymm
  rw [← e, ← (shatters_iff_ncard C S).1 hS]
  exact trace_ncard_le_growth C le_rfl

/-- If the trace on `S` shatters `T ⊆ S`, then so does the class. -/
theorem shatters_of_trace {C : Set (Set X)} {S T : Finset X} (hT : T ⊆ S)
    (h : Shatters (trace C S) T) : Shatters C T := by
  intro B hB
  obtain ⟨_, ⟨A, hA, rfl⟩, e⟩ := h B hB
  refine ⟨A, hA, ?_⟩
  rw [← e, Set.inter_assoc, Set.inter_eq_right.2 (coe_subset.2 hT)]

/-- Step 2, part (b): if no shattered set has more than `d` elements, then the growth function
is at most a sum of binomial coefficients. -/
theorem growth_le_sum {C : Set (Set X)} {d : ℕ} (h : DimLE C d) (n : ℕ) :
    growth C n ≤ ∑ i ∈ range (d + 1), n.choose i := by
  apply growth_le
  intro S hS
  refine le_trans ?_ (sum_le_sum fun i _ => Nat.choose_le_choose i hS)
  by_contra hc
  obtain ⟨T, hT, e, hs⟩ := SauerShifting.sauer S (trace C S) (trace_subset C S) d (not_le.1 hc)
  have := h T (shatters_of_trace hT hs)
  omega

/-- Step 3, the weighted sum of binomial coefficients. -/
theorem sum_choose_le {d n : ℕ} (hd : 1 ≤ d) (hn : d ≤ n) :
    ((∑ i ∈ range (d + 1), n.choose i : ℕ) : ℝ) ≤ (Real.exp 1 * n / d) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := hd0.trans_le (by exact_mod_cast hn)
  have h1 : (1 : ℝ) ≤ n / d := (one_le_div hd0).2 (by exact_mod_cast hn)
  calc ((∑ i ∈ range (d + 1), n.choose i : ℕ) : ℝ)
      = ∑ i ∈ range (d + 1), (n.choose i : ℝ) := by push_cast; rfl
    _ ≤ ∑ i ∈ range (d + 1), (n / d : ℝ) ^ d * ((d / n : ℝ) ^ i * n.choose i) := by
        refine sum_le_sum fun i hi => ?_
        have hi : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
        have e : (n / d : ℝ) ^ d * (d / n : ℝ) ^ i = (n / d : ℝ) ^ (d - i) := by
          rw [← inv_div (n : ℝ) d, inv_pow, pow_sub₀ _ (by positivity) hi]
        rw [← mul_assoc, e]
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ h1)
    _ = (n / d : ℝ) ^ d * ∑ i ∈ range (d + 1), (d / n : ℝ) ^ i * n.choose i := by rw [mul_sum]
    _ ≤ (n / d : ℝ) ^ d * ∑ i ∈ range (n + 1), (d / n : ℝ) ^ i * n.choose i := by
        gcongr
    _ = (n / d : ℝ) ^ d * (1 + d / n) ^ n := by
        rw [add_comm (1 : ℝ), add_pow]
        simp
    _ ≤ (n / d : ℝ) ^ d * Real.exp d := by
        gcongr
        calc (1 + d / n : ℝ) ^ n ≤ Real.exp (d / n) ^ n := by
              gcongr
              rw [add_comm]
              exact Real.add_one_le_exp _
          _ = Real.exp d := by rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn0.ne']
    _ = (Real.exp 1 * n / d) ^ d := by
        rw [mul_div_assoc, mul_pow, ← Real.exp_natCast_mul, mul_one, mul_comm]

/-- Step 3, part (c). -/
theorem growth_le_pow {C : Set (Set X)} {d n : ℕ} (h : DimLE C d) (hd : 1 ≤ d) (hn : d ≤ n) :
    (growth C n : ℝ) ≤ (Real.exp 1 * n / d) ^ d :=
  (Nat.cast_le.2 (growth_le_sum h n)).trans (sum_choose_le hd hn)

/-- `prob.learning.growth.proof`. (a) For infinite dimension the growth function is `2 ^ n`.
(b) For dimension `d` it is at most `∑_{i ≤ d} (n choose i)`. (c) If moreover `1 ≤ d ≤ n`, it is
at most `(e n / d) ^ d`. -/
theorem growth_bounds (C : Set (Set X)) :
    (DimInfinite C → ∀ n, growth C n = 2 ^ n) ∧
    (∀ d, DimEq C d → ∀ n, growth C n ≤ ∑ i ∈ range (d + 1), n.choose i) ∧
    (∀ d, DimEq C d → 1 ≤ d → ∀ n, d ≤ n →
      (growth C n : ℝ) ≤ (Real.exp 1 * n / d) ^ d) :=
  ⟨growth_eq_two_pow, fun _ h => growth_le_sum h.2, fun _ h hd _ hn => growth_le_pow h.2 hd hn⟩

end Arche.Lessons.Learning.Growth
