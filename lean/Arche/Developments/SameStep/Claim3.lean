import Arche.Lessons.First.W1Numbers.Laws
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.SameStep.Claim3

open Arche.Lessons.First.W1Numbers.Laws

/-!
Certificate for the claim `m3` of `dev.set.numbers.laws.same-step`, stated in the section "Where it
stops". `IsPower pow` says that `pow m 0 = 1` and `pow m (n + 1) = pow m n * m`.
-/

universe u v

/-- The powers of Lean have the two defining equations. -/
theorem isPower : IsPower fun m n => m ^ n := ⟨fun m => Nat.pow_zero m, fun m n => Nat.pow_succ (n := m) (m := n)⟩

/-- `0 ^ m = 0` for `m ≠ 0`. -/
theorem zero_pow' {m : ℕ} (hm : m ≠ 0) : (0 : ℕ) ^ m = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Nat.pow_succ, Nat.mul_zero]

/-- The claim `m3`. -/
theorem certificate :
    -- the powers `m ^ n` are the only operation with `m ^ 0 = 1` and `m ^ (n + 1) = m ^ n * m`
    (IsPower (fun m n => m ^ n) ∧ ∀ pow, IsPower pow → pow = fun m n => m ^ n) ∧
    (2 : ℕ) ^ 5 = 32 ∧ (5 : ℕ) ^ 2 = 25 ∧
    (∀ m : ℕ, m ≠ 0 → (0 : ℕ) ^ m = 0) ∧ (0 : ℕ) ^ 0 = 1 ∧
    -- the first values of `n ↦ n ^ m` and `n ↦ m ^ n`
    (∀ m : ℕ, m ≠ 0 → (fun n : ℕ => n ^ m) 0 = 0) ∧ (∀ m : ℕ, (fun n : ℕ => m ^ n) 0 = 1) ∧
    (∀ k m n : ℕ, k ^ (m + n) = k ^ m * k ^ n) ∧ (∀ k m n : ℕ, k ^ (m * n) = (k ^ m) ^ n) ∧
    ((2 : ℕ) ^ 1) ^ 2 ≠ 2 ^ (1 ^ 2) ∧
    -- the number of maps from a set with `m` elements to a set with `k` elements
    ∀ (M : Type u) (K : Type v) [Finite M] [Finite K] (m k : ℕ), Nat.card M = m → Nat.card K = k →
      Finite (M → K) ∧ Nat.card (M → K) = k ^ m := by
  refine ⟨⟨isPower, fun pow h => powers_false.2.1.unique h isPower⟩, by norm_num, by norm_num,
    fun _ => zero_pow', rfl, fun _ => zero_pow', fun _ => rfl,
    fun k m n => (power_rules isPower k m n).1, fun k m n => (power_rules isPower k m n).2.symm,
    by norm_num, ?_⟩
  rintro M K _ _ m k rfl rfl
  exact ⟨inferInstance, Nat.card_fun⟩

end Arche.Developments.SameStep.Claim3
