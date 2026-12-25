import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.OneAndAll.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.spaces.solutions.one-and-all`, stated in
the problem "The sum of the first Fibonacci numbers".
-/

/-- The Fibonacci numbers, as integers: 0, 1, and then each the sum of the two before it. -/
def F : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => F (n + 1) + F n

/-- The sum of the Fibonacci numbers from `F 0` to `F n`. -/
def S (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), F i

/-- The sum up to `F n` is `F (n + 2) - 1`. -/
theorem sum_eq (n : ℕ) : S n = F (n + 2) - 1 := by
  induction n with
  | zero => simp [S, F]
  | succ n ih =>
    have e : S (n + 1) = S n + F (n + 1) := Finset.sum_range_succ _ _
    have e' : F (n + 3) = F (n + 2) + F (n + 1) := rfl
    rw [e, ih, e']
    ring

/-- The claim `m6`. The constant is looked for among the real numbers. -/
theorem certificate :
    -- the Fibonacci numbers
    (F 0 = 0 ∧ F 1 = 1 ∧ ∀ n, F (n + 2) = F (n + 1) + F n) ∧
    -- the rule of the sums
    (∀ n, S (n + 2) = S (n + 1) + S n + 1) ∧
    -- the only constant sequence with this rule
    (∀ c : ℝ, (∀ n : ℕ, (fun _ : ℕ => c) (n + 2) = (fun _ : ℕ => c) (n + 1)
      + (fun _ : ℕ => c) n + 1) ↔ c = -1) ∧
    -- the formula
    (∀ n, S n = F (n + 2) - 1) := by
  refine ⟨⟨rfl, rfl, fun _ => rfl⟩, fun n => ?_, fun c => ⟨fun h => ?_, ?_⟩, sum_eq⟩
  · have e : F (n + 4) = F (n + 3) + F (n + 2) := rfl
    rw [sum_eq, sum_eq, sum_eq, e]
    ring
  · have := h 0
    simp only at this
    linarith
  · rintro rfl n
    norm_num

end Arche.Developments.OneAndAll.Claim6
