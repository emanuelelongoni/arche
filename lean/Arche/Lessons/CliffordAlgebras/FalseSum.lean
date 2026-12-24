import Arche.Lessons.SumsOfSquares.ThreeSquares
import Arche.Lessons.CliffordAlgebras.Hurwitz

namespace Arche.Lessons.CliffordAlgebras.FalseSum

/-- An integer that is a sum of three squares of integers. -/
def SumOfThree (m : ℤ) : Prop := ∃ x y z : ℤ, m = x ^ 2 + y ^ 2 + z ^ 2

lemma three : SumOfThree 3 := ⟨1, 1, 1, by norm_num⟩
lemma five : SumOfThree 5 := ⟨2, 1, 0, by norm_num⟩

/-- `15 = 8 * 1 + 7`, so the cited theorem on the numbers `4 ^ a * (8 * b + 7)` applies. -/
lemma fifteen : ¬ SumOfThree 15 := by
  rintro ⟨x, y, z, h⟩
  refine SumsOfSquares.ThreeSquares.obstruction 0 1 x y z ?_
  rw [← h]; norm_num

/-- The claim that products of sums of three integer squares are
sums of three integer squares is false: `3 * 5 = 15`. -/
theorem refuted :
    (SumOfThree 3 ∧ SumOfThree 5 ∧ ¬ SumOfThree (3 * 5)) ∧
    ¬ ∀ m k : ℤ, SumOfThree m → SumOfThree k → SumOfThree (m * k) := by
  have h : ¬ SumOfThree (3 * 5) := by norm_num [fifteen]
  exact ⟨⟨three, five, h⟩, fun claim => h (claim 3 5 three five)⟩

/-- The formula for two squares, whose entries are bilinear in the two lists. -/
theorem two_squares (x₁ x₂ y₁ y₂ : ℝ) :
    (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) =
      (x₁ * y₁ - x₂ * y₂) ^ 2 + (x₁ * y₂ + x₂ * y₁) ^ 2 := by ring

/-- There is no formula for three squares, even with real coefficients: `ρ(3) = 1 < 3`. -/
theorem no_three_squares : ¬ ∃ f : Defs.E 3 →ₗ[ℝ] Defs.E 3 →ₗ[ℝ] Defs.E 3,
    ∀ x y, ‖f x y‖ = ‖x‖ * ‖y‖ := by
  intro h
  have := (Hurwitz.hurwitz.2.1 0 0 3 3 (by norm_num) (by decide) (by norm_num)).1 h
  norm_num at this

/-- For `n` squares there is a formula with entries that are bilinear in the two lists of real
numbers exactly for `n = 1, 2, 4, 8`. -/
theorem formulas (n : ℕ) (hn : 1 ≤ n) :
    (∃ f : Defs.E n →ₗ[ℝ] Defs.E n →ₗ[ℝ] Defs.E n, ∀ x y, ‖f x y‖ = ‖x‖ * ‖y‖) ↔
      n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 :=
  (Hurwitz.exists_iff hn hn).trans (Hurwitz.rho_self n hn)

/-- ring.clifford.false-sum.witness. The claim about integers fails for `3 * 5 = 15`. What is true:
the formula for two squares; for `n` squares of real numbers a bilinear formula exists exactly for
`n = 1, 2, 4, 8`, so there is none for three; and every nonnegative real number is a square, so
over the real numbers the claim is true and empty. -/
theorem false_sum :
    ((SumOfThree 3 ∧ SumOfThree 5 ∧ ¬ SumOfThree (3 * 5)) ∧
      ¬ ∀ m k : ℤ, SumOfThree m → SumOfThree k → SumOfThree (m * k)) ∧
    (∀ x₁ x₂ y₁ y₂ : ℝ, (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) =
      (x₁ * y₁ - x₂ * y₂) ^ 2 + (x₁ * y₂ + x₂ * y₁) ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n → ((∃ f : Defs.E n →ₗ[ℝ] Defs.E n →ₗ[ℝ] Defs.E n,
      ∀ x y, ‖f x y‖ = ‖x‖ * ‖y‖) ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)) ∧
    (¬ ∃ f : Defs.E 3 →ₗ[ℝ] Defs.E 3 →ₗ[ℝ] Defs.E 3, ∀ x y, ‖f x y‖ = ‖x‖ * ‖y‖) ∧
    (∀ s : ℝ, 0 ≤ s → ∃ x : ℝ, s = x ^ 2) :=
  ⟨refuted, two_squares, formulas, no_three_squares, fun s hs => ⟨√s, (Real.sq_sqrt hs).symm⟩⟩

end Arche.Lessons.CliffordAlgebras.FalseSum
