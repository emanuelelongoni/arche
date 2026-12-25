import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Developments.AddingAndScaling.Claim8

/-!
Certificate for the claim `m8` of `dev.lin.spaces.laws.adding-and-scaling`, stated in the problem
"The hundredth Fibonacci number".

`n % 11` is the remainder of `n` on division by 11.
-/

/-- The formula with the powers of 4 and of 8, for the Fibonacci numbers of Mathlib. -/
theorem fib_mod (n : ℕ) : Nat.fib n % 11 = (8 * 4 ^ n + 3 * 8 ^ n) % 11 := by
  have h : ∀ n, Nat.fib n % 11 = (8 * 4 ^ n + 3 * 8 ^ n) % 11 ∧
      Nat.fib (n + 1) % 11 = (8 * 4 ^ (n + 1) + 3 * 8 ^ (n + 1)) % 11 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.fib_add_two]
      obtain ⟨h1, h2⟩ := ih
      simp only [pow_succ] at h2 ⊢
      omega
  exact (h n).1

/-- The claim `m8`, for the sequence `F` that is given by its first two terms and the rule. -/
theorem certificate (F : ℕ → ℕ) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hF : ∀ n, F (n + 2) = F (n + 1) + F n) :
    -- the remainders by 11 repeat after ten steps
    (∀ n, F (n + 10) % 11 = F n % 11) ∧
    -- 11 divides the hundredth number, but not the next two
    (11 ∣ F 100 ∧ ¬ 11 ∣ F 101 ∧ ¬ 11 ∣ F 102) ∧
    -- the formula
    (∀ n, F n % 11 = (8 * 4 ^ n + 3 * 8 ^ n) % 11) ∧
    -- 8 and 3 are the only such numbers from 0 to 10
    (∀ p ≤ 10, ∀ q ≤ 10, (∀ n, F n % 11 = (p * 4 ^ n + q * 8 ^ n) % 11) → p = 8 ∧ q = 3) ∧
    -- the hundredth number has 21 digits
    (Nat.digits 10 (F 100)).length = 21 := by
  have hfib : F = Nat.fib := by
    have h : ∀ n, F n = Nat.fib n ∧ F (n + 1) = Nat.fib (n + 1) := by
      intro n
      induction n with
      | zero => exact ⟨h0, h1⟩
      | succ n ih => exact ⟨ih.2, by rw [hF, Nat.fib_add_two, ih.1, ih.2, add_comm]⟩
    exact funext fun n => (h n).1
  subst hfib
  refine ⟨fun n => ?_, by norm_num, fib_mod, fun p hp q hq h => ?_, by norm_num⟩
  · rw [fib_mod, fib_mod n, pow_add, pow_add]
    omega
  · have e0 := h 0
    have e1 := h 1
    norm_num at e0 e1
    omega

end Arche.Developments.AddingAndScaling.Claim8
