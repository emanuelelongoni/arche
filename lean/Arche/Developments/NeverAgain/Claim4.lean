import Arche.Lessons.Next.N1Gaussian.Directions

set_option autoImplicit false

namespace Arche.Developments.NeverAgain.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.gauss.directions.never-again`, the section
"An angle for each prime". It uses the certificate of `ring.gauss.directions`.
-/

open Complex Arche.Lessons.Next.N1Gaussian.Directions

/-- The claim `m4`. -/
theorem certificate (a b : ℤ) (h : ¬ (a = 0 ∧ b = 0)) :
    (∃ n : ℕ, 1 ≤ n ∧ ∃ r : ℝ, 0 < r ∧ (a + b * I : ℂ) ^ n = r) ↔
      a = 0 ∨ b = 0 ∨ a = b ∨ a = -b := by
  obtain ⟨π, hπ⟩ := directions_theorem.1
  have h0 : (a + b * I : ℂ) ≠ 0 := fun e =>
    h ⟨by simpa using congrArg re e, by simpa using congrArg im e⟩
  rw [← abs_eq_abs, ← part_c hπ a b h, step6 h0]
  simp only [SameDir, mul_one]

end Arche.Developments.NeverAgain.Claim4
