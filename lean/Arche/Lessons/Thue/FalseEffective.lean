import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# A bound from the comparison of two approximations
-/

namespace Arche.Lessons.Thue.FalseEffective

/-- The condition on the set `S`: an element that is at least `Q` limits all elements. -/
def Condition (Q : ℕ) (R : ℕ → ℕ) (S : Set ℕ) : Prop :=
  ∀ q₁ ∈ S, ∀ q₂ ∈ S, Q ≤ q₁ → q₂ < R q₁

/-- The false claim: a bound that depends only on `Q` and `R`. -/
def Claim : Prop :=
  ∀ (Q : ℕ) (R : ℕ → ℕ), ∃ B : ℝ, ∀ S : Set ℕ, Condition Q R S → ∀ q ∈ S, (q : ℝ) ≤ B

/-- What is true: each single set with the condition is bounded. -/
theorem bounded_of_condition {Q : ℕ} {R : ℕ → ℕ} {S : Set ℕ} (h : Condition Q R S) :
    BddAbove S := by
  by_cases hS : ∃ q ∈ S, Q ≤ q
  · obtain ⟨q, hq, hQ⟩ := hS
    exact ⟨R q, fun s hs => (h q hq s hs hQ).le⟩
  · push Not at hS
    exact ⟨Q, fun s hs => (hS s hs).le⟩

/-- For `Q = 1` and `R q = q + 1` each set `{n}` satisfies the condition. -/
theorem condition_singleton (n : ℕ) : Condition 1 (fun q => q + 1) {n} := by
  rintro q₁ rfl q₂ rfl -
  exact Nat.lt_succ_self _

/-- nt.thue.false-effective.witness. The claim is false: `Q = 1`, `R q = q + 1` and the sets with
one element have no common bound. -/
theorem claim_false : ¬ Claim := by
  intro h
  obtain ⟨B, hB⟩ := h 1 fun q => q + 1
  have := hB {⌊B⌋₊ + 1} (condition_singleton _) _ rfl
  push_cast at this
  exact absurd this (not_le.mpr (Nat.lt_floor_add_one B))

end Arche.Lessons.Thue.FalseEffective
