import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace Arche.Developments.SameStep.Claim5

/-!
Certificate for the claim `m5` of `dev.set.numbers.laws.same-step`, stated in the problem "Two
shuffles". For a map `f` of a set to itself, `f^[n]` is `f` done `n` times.
-/

universe u

/-- First step of the solution: `b ^ n` can be exchanged with `a`. -/
theorem past {X : Type u} {a b : X → X} (h : a ∘ b = b ∘ a) (n : ℕ) : b^[n] ∘ a = a ∘ b^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc b^[n + 1] ∘ a = b^[n] ∘ (b ∘ a) := rfl
      _ = (b^[n] ∘ a) ∘ b := by rw [← h]; rfl
      _ = a ∘ b^[n + 1] := by rw [ih]; rfl

/-- Second step of the solution. -/
theorem iterate_comp {X : Type u} {a b : X → X} (h : a ∘ b = b ∘ a) (n : ℕ) :
    (a ∘ b)^[n] = a^[n] ∘ b^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc (a ∘ b)^[n + 1] = (a^[n] ∘ b^[n]) ∘ (a ∘ b) := by rw [Function.iterate_succ, ih]
      _ = a^[n] ∘ (b^[n] ∘ a) ∘ b := rfl
      _ = a^[n + 1] ∘ b^[n + 1] := by rw [past h]; rfl

/-- The set `{1, 2, 3}`. -/
inductive Three
  | one | two | three

open Three

/-- `a` exchanges `1` and `2`. -/
def a : Three → Three
  | one => two
  | two => one
  | three => three

/-- `b` exchanges `2` and `3`. -/
def b : Three → Three
  | one => one
  | two => three
  | three => two

/-- The claim `m5`. -/
theorem certificate :
    (∀ (X : Type u) (a b : X → X), a ∘ b = b ∘ a → ∀ n, (a ∘ b)^[n] = a^[n] ∘ b^[n]) ∧
    a^[2] ∘ b^[2] = id ∧ (a ∘ b) one = two ∧ (a ∘ b) two = three ∧ (a ∘ b)^[2] one = three ∧
    (a ∘ b)^[2] ≠ a^[2] ∘ b^[2] := by
  refine ⟨fun X a b h => iterate_comp h, funext fun x => by cases x <;> rfl, rfl, rfl, rfl,
    fun h => ?_⟩
  exact Three.noConfusion (congrFun h one : three = one)

end Arche.Developments.SameStep.Claim5
