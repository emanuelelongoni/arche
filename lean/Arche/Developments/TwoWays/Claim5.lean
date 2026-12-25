import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoWays.Claim5

open Finset

/-!
Certificate for the claim `m5` of `dev.comb.tally.double-count.two-ways`, the problem "Close to a whole
number".

`Int.fract t` is the number `r` with `0 ≤ r < 1` for which `t - r` is a whole number, the `r_k` of the
reading for `t = k x`. The piece in which it lies is the number `j` with `j / N ≤ r < (j + 1) / N`.
-/

/-- Among `x, 2x, …, Nx` one is closer than `1 / N` to a whole number: `N + 1` remainders lie in `N`
pieces. -/
theorem close (x : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ ∃ q : ℤ, |k * x - q| < 1 / N := by
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  let r : ℕ → ℝ := fun k => Int.fract (k * x)
  have maps : ∀ k ∈ range (N + 1), ⌊r k * N⌋₊ ∈ range N := by
    intro k _
    rw [mem_range, Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) pos.le)]
    exact mul_lt_of_lt_one_left pos (Int.fract_lt_one _)
  -- two remainders in the same piece
  have key : ∃ k l : ℕ, k < l ∧ l ≤ N ∧ ⌊r k * N⌋₊ = ⌊r l * N⌋₊ := by
    obtain ⟨k, hk, l, hl, ne, e⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
    rw [mem_range] at hk hl
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨k, l, h, by omega, e⟩
    · exact ⟨l, k, h, by omega, e.symm⟩
  obtain ⟨k, l, hkl, hl, e⟩ := key
  refine ⟨l - k, by omega, by omega, ⌊l * x⌋ - ⌊k * x⌋, ?_⟩
  have diff : ((l - k : ℕ) : ℝ) * x - ((⌊l * x⌋ - ⌊k * x⌋ : ℤ) : ℝ) = r l - r k := by
    simp only [r, Int.fract]
    push_cast [Nat.cast_sub hkl.le]
    ring
  have k1 := Nat.floor_le (mul_nonneg (Int.fract_nonneg (k * x)) pos.le)
  have k2 := Nat.lt_floor_add_one (r k * N)
  have l1 := Nat.floor_le (mul_nonneg (Int.fract_nonneg (l * x)) pos.le)
  have l2 := Nat.lt_floor_add_one (r l * N)
  change (⌊r k * N⌋₊ : ℝ) ≤ r k * N at k1
  change (⌊r l * N⌋₊ : ℝ) ≤ r l * N at l1
  rw [e] at k1 k2
  have scale : |r l - r k| * N = |(r l - r k) * N| := by rw [abs_mul, abs_of_pos pos]
  rw [diff, lt_div_iff₀ pos, scale, abs_lt]
  constructor <;> linarith [sub_mul (r l) (r k) (N : ℝ)]

/-- The claim `m5`. -/
theorem certificate :
    (∀ (x : ℝ) (N : ℕ), 1 ≤ N →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ ∃ q : ℤ, |k * x - q| < 1 / N) ∧
    -- `x = √2` and `N = 5`: one may take `k = 5` and `q = 7`
    |5 * √2 - 7| < 1 / 5 ∧
    (7.071 < 5 * √2 ∧ 5 * √2 < 7.0711) := by
  have h1 : (1.4142 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : √2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨close, ?_, by linarith, by linarith⟩
  rw [abs_lt]
  constructor <;> linarith

end Arche.Developments.TwoWays.Claim5
