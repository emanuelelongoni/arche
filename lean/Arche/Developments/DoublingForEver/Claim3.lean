import Arche.Developments.DoublingForEver.Claim1
import Mathlib.Data.Nat.Fib.Basic

set_option autoImplicit false

open Filter

namespace Arche.Developments.DoublingForEver.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.tauberian.methods.doubling-for-ever`, the exercise "What the
rules decide". The numbers are the elements of any field of characteristic `0`.
-/

/-- The terms `1, 0, -1, 1, 0, -1, …`. -/
def three (K : Type*) [Field K] (n : ℕ) : K :=
  if n % 3 = 0 then 1 else if n % 3 = 1 then 0 else -1

/-- The terms `1, 1, 2, 3, 5, 8, …`. -/
def fibonacci (K : Type*) [Field K] (n : ℕ) : K := Nat.fib (n + 1)

/-- Three neighbours in `1, 0, -1, 1, 0, -1, …` add up to `0`. -/
theorem three_sum (K : Type*) [Field K] (n : ℕ) : three K n + three K (n + 1) + three K (n + 2) = 0 := by
  unfold three
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [Nat.add_mod, h]

/-- The claim `m3`. -/
theorem certificate {K : Type*} [Field K] [CharZero K] :
    -- the terms are the ones of the exercise
    ((∀ k, three K (3 * k) = 1 ∧ three K (3 * k + 1) = 0 ∧ three K (3 * k + 2) = -1) ∧
      fibonacci K 0 = 1 ∧ fibonacci K 1 = 1 ∧
      ∀ n, fibonacci K (n + 2) = fibonacci K n + fibonacci K (n + 1)) ∧
    -- whatever the method is, the series can get only these numbers
    (∀ M : Method K,
      (∀ z : K, z ≠ 1 → ∀ h : (fun n : ℕ => z ^ n) ∈ M.V, M.m ⟨_, h⟩ = 1 / (1 - z)) ∧
      (∀ h : three K ∈ M.V, M.m ⟨_, h⟩ = 2 / 3) ∧
      (∀ h : fibonacci K ∈ M.V, M.m ⟨_, h⟩ = -1)) ∧
    -- and for each of them there is a method that gives it a number
    ((∀ z : K, z ≠ 1 → ∃ M : Method K, (fun n : ℕ => z ^ n) ∈ M.V) ∧
      (∃ M : Method K, three K ∈ M.V) ∧ ∃ M : Method K, fibonacci K ∈ M.V) := by
  have fib : ∀ n, fibonacci K (n + 2) = fibonacci K n + fibonacci K (n + 1) := fun n => by
    simp only [fibonacci]
    rw [show n + 2 + 1 = n + 1 + 2 by ring, Nat.fib_add_two]
    push_cast; rfl
  refine ⟨⟨fun k => ⟨by simp [three], by simp [three, Nat.add_mod], by simp [three, Nat.add_mod]⟩,
    by simp [fibonacci], by simp [fibonacci], fib⟩,
    fun M => ⟨fun z hz h => M.geometric hz h, fun h => ?_, fun h => ?_⟩, fun z hz =>
      ⟨.recurrence z 0 (by simpa [sub_eq_zero] using hz.symm), .of_forall fun n => by ring⟩,
      ⟨.recurrence (-1) (-1) (by norm_num), .of_forall fun n => by
        linear_combination three_sum K n⟩,
      ⟨.recurrence 1 1 (by norm_num), .of_forall fun n => by linear_combination fib n⟩⟩
  · -- `a`, `b = a - 1` and `c = b - 0` add up to `0`
    have h1 := (M.shift_mem _).1 h
    have h2 := (M.shift_mem _).1 h1
    have e1 := M.map_eq _ h
    have e2 := M.map_eq _ h1
    have h3 := M.V.add_mem h h1
    have e3 := M.sum h h1 h3 fun _ => rfl
    have e4 := M.sum h3 h2 M.V.zero_mem fun n => (three_sum K n).symm
    have e5 : M.m ⟨0, M.V.zero_mem⟩ = 0 := map_zero M.m
    have t0 : three K 0 = 1 := by simp [three]
    have t1 : shift (three K) 0 = 0 := by simp [three, shift]
    rw [t0] at e1
    rw [t1] at e2
    rw [e5, e3] at e4
    linear_combination (2 / 3 : K) * e1 + (1 / 3 : K) * e2 - (1 / 3 : K) * e4
  · -- without two terms it is the series without one term plus the series itself
    have h1 := (M.shift_mem _).1 h
    have h2 := (M.shift_mem _).1 h1
    have e1 := M.map_eq _ h
    have e2 := M.map_eq _ h1
    have e3 := M.sum h h1 h2 fib
    have t0 : fibonacci K 0 = 1 := by simp [fibonacci]
    have t1 : shift (fibonacci K) 0 = 1 := by simp [fibonacci, shift]
    rw [t0] at e1
    rw [t1] at e2
    linear_combination -e2 - e3

end Arche.Developments.DoublingForEver.Claim3
