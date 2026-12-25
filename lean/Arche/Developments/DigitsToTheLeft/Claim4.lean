import Arche.Developments.DigitsToTheLeft.Size

/-!
Certificate for the claim `m4` of `dev.nt.digits.expansion.digits-to-the-left`, stated in the section
"What is small here?".

`Size.size x` is the size `|x|` of a `p`-adic integer. The first two conjuncts say what it is.
-/

set_option autoImplicit false

namespace Arche.Developments.DigitsToTheLeft.Claim4

open Arche.Lessons.First.W8Digits Arche.Lessons.First.W8Digits.System
open Arche.Lessons.First.W8Digits.Expansion Size Filter Topology

instance five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The remainders modulo `p ^ n` are equal exactly if the last `n` digits are. -/
theorem same_digits {p : ℕ} [Fact p.Prime] {x y : Adic p} {a b : ℕ → ℤ} (ha : IsExpansion x a)
    (hb : IsExpansion y b) (n : ℕ) : rem x n = rem y n ↔ ∀ i < n, a i = b i := by
  constructor
  · intro h i hi
    have e : ∀ m ≤ n, rem x m = rem y m := fun m hm =>
      cls_eq_iff.mp (cls_of_le hm (cls_eq_iff.mpr h))
    refine mul_right_cancel₀ (pos_pow (g := p) i).ne' ?_
    rw [← ha.succ i, ← hb.succ i, e i hi.le, e (i + 1) hi]
  · intro h
    rw [ha.2, hb.2]
    exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- The claim `m4`. -/
theorem certificate :
    (∀ (p : ℕ) [Fact p.Prime],
      -- |x| = p ^ (-v) if x is not 0 and ends in exactly v zeros, and |0| = 0
      (∀ (x : Adic p) (a : ℕ → ℤ), IsExpansion x a → x ≠ 0 →
        ∃ v : ℕ, (∀ i < v, a i = 0) ∧ a v ≠ 0 ∧ size x = (p : ℝ) ^ (-(v : ℤ))) ∧
      size (0 : Adic p) = 0 ∧
      -- |x y| = |x| |y|
      (∀ x y : Adic p, size (x * y) = size x * size y) ∧
      -- |x + y| ≤ max (|x|, |y|)
      (∀ x y : Adic p, size (x + y) ≤ max (size x) (size y)) ∧
      -- a finite sum of numbers of size at most ε has a size at most ε (for a sum without terms
      -- one needs ε ≥ 0)
      (∀ (k : ℕ) (f : Fin k → Adic p) (ε : ℝ), 0 < k ∨ 0 ≤ ε → (∀ i, size (f i) ≤ ε) →
        size (∑ i, f i) ≤ ε) ∧
      -- |x - y| ≤ p ^ (-n) if and only if the last n digits are the same
      (∀ (x y : Adic p) (a b : ℕ → ℤ), IsExpansion x a → IsExpansion y b → ∀ n : ℕ,
        size (x - y) ≤ (p : ℝ) ^ (-(n : ℤ)) ↔ ∀ i < n, a i = b i) ∧
      -- the powers p ^ n tend to 0
      Tendsto (fun n : ℕ => size ((p : Adic p) ^ n - 0)) atTop (𝓝 0)) ∧
    -- for p = 5 the sums 4 + 4 * 5 + ⋯ + 4 * 5 ^ (n - 1) tend to -1
    Tendsto (fun n : ℕ => size ((∑ i ∈ Finset.range n, 4 * (5 : Adic 5) ^ i) - (-1))) atTop
      (𝓝 0) := by
  have lim : ∀ (p : ℕ) [Fact p.Prime],
      Tendsto (fun n : ℕ => size ((p : Adic p) ^ n)) atTop (𝓝 0) := fun p _ => by
    simp only [size_pow, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr p_pos.le)
      (inv_lt_one_of_one_lt₀ one_lt_p)
  refine ⟨fun p _ => ⟨fun x a h hx => ?_, size_zero, size_mul, size_add, fun k f ε hk h => ?_,
    fun x y a b ha hb n => ?_, by simpa using lim p⟩, ?_⟩
  · obtain ⟨v, h0, hv⟩ := Units.first h hx
    exact ⟨v, h0, hv, by rw [size_eq h h0 hv, zpow_neg, zpow_natCast]⟩
  · refine size_sum _ f ?_ fun i _ => h i
    exact hk.elim (fun hk => (size_nonneg _).trans (h ⟨0, hk⟩)) id
  · rw [zpow_neg, zpow_natCast, size_sub_le_iff, same_digits ha hb]
  · refine (lim 5).congr fun n => ?_
    congr 1
    have := geom_sum_mul (5 : Adic 5) n
    rw [← Finset.mul_sum]
    push_cast
    linear_combination -this

end Arche.Developments.DigitsToTheLeft.Claim4
