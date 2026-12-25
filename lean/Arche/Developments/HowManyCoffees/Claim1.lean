import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HowManyCoffees.Claim1

/-!
Certificate for the claim `m1` of `dev.alg.closure.adjoint-exists.how-many-coffees`, stated in the opening
and in the section "The best answer".

`⌊r⌋₊` is the real number `r ≥ 0` rounded down to a natural number, and "the greatest `x` with a
property" is Mathlib's `IsGreatest`.
-/

/-- The claim `m1`. -/
theorem certificate :
    -- `3x ≤ y` holds exactly when `x ≤ ⌊y/3⌋`
    (∀ x y : ℕ, 3 * x ≤ y ↔ x ≤ ⌊(y : ℝ) / 3⌋₊) ∧
    -- with `f(x) = 3x + 1` nothing is allowed for `y = 0`
    (¬ ∃ x : ℕ, 3 * x + 1 ≤ 0) ∧
    -- and for `y ≥ 1` the greatest allowed number is `⌊(y - 1)/3⌋`
    (∀ y : ℕ, 1 ≤ y → IsGreatest {x : ℕ | 3 * x + 1 ≤ y} ⌊((y : ℝ) - 1) / 3⌋₊) ∧
    -- if `f` respects the order, the line says that `g(y)` is the greatest `x` with `f(x) ≤ y`
    ∀ (L Q : Type*) [PartialOrder L] [PartialOrder Q] (f : L → Q) (g : Q → L), Monotone f →
      ((∀ x y, f x ≤ y ↔ x ≤ g y) ↔ ∀ y, IsGreatest {x | f x ≤ y} (g y)) := by
  have third : ∀ x y : ℕ, 3 * x ≤ y ↔ x ≤ ⌊(y : ℝ) / 3⌋₊ := by
    intro x y
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by norm_num)]
    norm_cast
    omega
  refine ⟨third, by simp, fun y hy => ?_, fun L Q _ _ f g hf => ⟨fun h y => ?_, fun h x y => ?_⟩⟩
  · rw [show (y : ℝ) - 1 = ((y - 1 : ℕ) : ℝ) by push_cast [hy]; ring]
    constructor
    · have := (third _ (y - 1)).2 le_rfl
      simp only [Set.mem_ofPred_eq]
      omega
    · intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      exact (third _ _).1 (by omega)
  · exact ⟨(h _ y).2 le_rfl, fun x hx => (h x y).1 hx⟩
  · exact ⟨fun hx => (h y).2 hx, fun hx => (hf hx).trans (h y).1⟩

end Arche.Developments.HowManyCoffees.Claim1
