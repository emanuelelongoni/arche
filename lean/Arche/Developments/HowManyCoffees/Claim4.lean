import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HowManyCoffees.Claim4

/-!
Certificate for the claim `m4` of `dev.alg.closure.adjoint-exists.how-many-coffees`, stated in the problem
"Rounding twice". `⌊r⌋₊` is a real number `r ≥ 0` rounded down to a natural number, `⌊r⌋` is the
greatest integer that is at most `r`, and `⌈r⌉` the smallest integer that is at least `r`.
-/

/-- Rounding down is the best answer to multiplication by `m`. -/
theorem le_floor_div {m : ℕ} (hm : 0 < m) (x : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    x ≤ ⌊r / m⌋₊ ↔ (m : ℝ) * x ≤ r := by
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by exact_mod_cast hm), mul_comm]

/-- The claim `m4`. -/
theorem certificate :
    -- `⌊⌊y/m⌋/n⌋ = ⌊y/(mn)⌋` for natural numbers `y`
    (∀ m n y : ℕ, 0 < m → 0 < n → ⌊(⌊(y : ℝ) / m⌋₊ : ℝ) / n⌋₊ = ⌊(y : ℝ) / (m * n)⌋₊) ∧
    -- `⌊⌊r⌋/n⌋ = ⌊r/n⌋` for real numbers `r`
    (∀ (n : ℕ) (r : ℝ), 0 < n → ⌊(⌊r⌋ : ℝ) / n⌋ = ⌊r / n⌋) ∧
    -- rounding up and rounding down are the two adjoints of the inclusion of the integers
    ∀ (r : ℝ) (z : ℤ), (⌈r⌉ ≤ z ↔ r ≤ z) ∧ ((z : ℝ) ≤ r ↔ z ≤ ⌊r⌋) := by
  refine ⟨fun m n y hm hn => ?_, fun n r hn => ?_, fun r z => ⟨Int.ceil_le, Int.le_floor.symm⟩⟩
  · -- the same `x` stand below the two numbers
    refine eq_of_forall_le_iff fun x => ?_
    have h1 : x ≤ ⌊(⌊(y : ℝ) / m⌋₊ : ℝ) / n⌋₊ ↔ n * x ≤ ⌊(y : ℝ) / m⌋₊ := by
      rw [le_floor_div hn x (Nat.cast_nonneg _)]
      exact_mod_cast Iff.rfl
    have h2 := le_floor_div (Nat.mul_pos hm hn) x (Nat.cast_nonneg (α := ℝ) y)
    rw [h1, le_floor_div hm _ (Nat.cast_nonneg y)]
    push_cast at h2 ⊢
    rw [h2, mul_assoc]
  · refine eq_of_forall_le_iff fun x => ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Int.le_floor, Int.le_floor, le_div_iff₀ hn', le_div_iff₀ hn']
    -- `xn` is an integer
    have h : x * n ≤ ⌊r⌋ ↔ ((x * n : ℤ) : ℝ) ≤ r := Int.le_floor
    rw [← Int.cast_natCast (R := ℝ) n, ← Int.cast_mul, Int.cast_le]
    exact h

end Arche.Developments.HowManyCoffees.Claim4
