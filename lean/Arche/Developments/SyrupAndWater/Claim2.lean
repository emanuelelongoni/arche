import Arche.Lessons.First.W5Exchange.FalseLimits

set_option autoImplicit false

namespace Arche.Developments.SyrupAndWater.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.exchange.limits.syrup-and-water`, stated in the section
"The same table in disguise" and in the pause on the three choices.
-/

open Filter Topology Set
open Arche.Lessons.First.W5Exchange.FalseLimits

/-- For `0 ≤ x ≤ 1` the powers never rise, so if `xᵏ` is not yet below `c` and `xᵏ⁺¹` is, then `k + 1`
is the least `n` with `xⁿ < c`. -/
theorem least {x c : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {k : ℕ} (before : c ≤ x ^ k)
    (now : x ^ (k + 1) < c) : IsLeast {n : ℕ | x ^ n < c} (k + 1) := by
  refine ⟨now, fun n hn => ?_⟩
  by_contra h
  exact (before.trans (pow_le_pow_of_le_one h0 h1 (by omega : n ≤ k))).not_gt hn

-- the numerals `0.996 ^ 574` and `0.996 ^ 575` are evaluated
set_option exponentiation.threshold 600 in
/-- The claim `m2`. -/
theorem certificate :
    -- the limits of the powers
    (∀ x : ℝ, 0 ≤ x → x < 1 → Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0)) ∧
    (∀ n : ℕ, (1 : ℝ) ^ n = 1) ∧
    -- each power is continuous, and the limit function on [0,1] is not continuous at 1
    (∀ n : ℕ, Continuous fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ n) ∧
    (∀ g : Icc (0 : ℝ) 1 → ℝ,
      (∀ x : Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => (x : ℝ) ^ n) atTop (𝓝 (g x))) →
      ¬ ContinuousAt g ⟨1, zero_le_one, le_rfl⟩) ∧
    -- the other order: for `x → 1` from below each power goes to 1
    (∀ n : ℕ, Tendsto (fun x : ℝ => x ^ n) (𝓝[<] 1) (𝓝 1)) ∧
    -- the numbers of the pause
    IsLeast {n : ℕ | (0.9 : ℝ) ^ n < 1 / 10} 22 ∧
    (∀ x : ℝ, 0 ≤ x → 9 / 10 < x ^ 22 → 0.995 < x) ∧
    IsLeast {n : ℕ | (0.996 : ℝ) ^ n < 1 / 10} 575 := by
  obtain ⟨cont, lim, jump, -⟩ := pointwise_limit_not_continuous
  refine ⟨fun x h0 h1 => tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1, one_pow, cont, ?_,
    two_orders.1, ?_, ?_, ?_⟩
  · intro g hg
    obtain rfl : g = powerLimit := funext fun x => tendsto_nhds_unique (hg x) (lim x)
    exact jump
  · exact least (k := 21) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro x h0 h
    by_contra hx
    have := pow_le_pow_left₀ h0 (not_lt.1 hx) 22
    norm_num at this h
    linarith
  · exact least (k := 574) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Arche.Developments.SyrupAndWater.Claim2
