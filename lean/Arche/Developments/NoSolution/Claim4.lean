import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open Matrix

namespace Arche.Developments.NoSolution.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.systems.obstruction.no-solution`, stated in the section
"Second proof", at the small system, and in the picture with the triangle of lines.
-/

/-- The matrix of the small system `x + y = b₁`, `x - y = b₂`, `3x + y = b₃`. -/
def A : Matrix (Fin 3) (Fin 2) ℚ := !![1, 1; 1, -1; 3, 1]

/-- The three left sides. -/
theorem A_mulVec (v : Fin 2 → ℚ) : A *ᵥ v = ![v 0 + v 1, v 0 - v 1, 3 * v 0 + v 1] := by
  ext i
  fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- The system has a solution exactly if `b₃ = 2b₁ + b₂`. -/
theorem solvable_iff (b₁ b₂ b₃ : ℚ) :
    (∃ x y : ℚ, x + y = b₁ ∧ x - y = b₂ ∧ 3 * x + y = b₃) ↔ b₃ = 2 * b₁ + b₂ := by
  constructor
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    ring
  · rintro rfl
    exact ⟨(b₁ + b₂) / 2, (b₁ - b₂) / 2, by ring, by ring, by ring⟩

/-- The image of the matrix consists of the columns at which the row `(-2, -1, 1)` is `0`. -/
theorem mem_image_iff (b : Fin 3 → ℚ) :
    b ∈ LinearMap.range A.mulVecLin ↔ ![-2, -1, 1] ⬝ᵥ b = 0 := by
  have h : b ∈ LinearMap.range A.mulVecLin ↔
      ∃ x y : ℚ, x + y = b 0 ∧ x - y = b 1 ∧ 3 * x + y = b 2 := by
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v 0, v 1, by simp [A_mulVec], by simp [A_mulVec], by simp [A_mulVec]⟩
    · rintro ⟨x, y, h₀, h₁, h₂⟩
      refine ⟨![x, y], ?_⟩
      ext i
      fin_cases i
      · simpa [A_mulVec] using h₀
      · simpa [A_mulVec] using h₁
      · simpa [A_mulVec] using h₂
  rw [h, solvable_iff]
  simp only [dotProduct, Fin.sum_univ_three, cons_val]
  constructor <;> intro e <;> linarith

/-- The two columns of the matrix are independent, so the image has the dimension `2`. -/
theorem finrank_image : Module.finrank ℚ (LinearMap.range A.mulVecLin) = 2 := by
  rw [LinearMap.finrank_range_of_inj]
  · simp
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h₀ := congrFun hv 0
    have h₁ := congrFun hv 1
    simp [A_mulVec] at h₀ h₁
    ext i
    fin_cases i
    · simp; linarith
    · simp; linarith

/-- The claim `m4`. -/
theorem certificate :
    -- the system has a solution exactly if `b₃ = 2b₁ + b₂`
    (∀ b₁ b₂ b₃ : ℚ,
      (∃ x y : ℚ, x + y = b₁ ∧ x - y = b₂ ∧ 3 * x + y = b₃) ↔ b₃ = 2 * b₁ + b₂) ∧
    -- the image is a plane, and the row `(-2, -1, 1)` is `0` on it and nowhere else
    (Module.finrank ℚ (LinearMap.range A.mulVecLin) = 2 ∧
      ∀ b, b ∈ LinearMap.range A.mulVecLin ↔ ![-2, -1, 1] ⬝ᵥ b = 0) ∧
    -- for `b = (4, 0, 4)` any two equations have exactly one common solution
    ((∃! p : ℚ × ℚ, p.1 + p.2 = 4 ∧ p.1 - p.2 = 0) ∧
      (∃! p : ℚ × ℚ, p.1 + p.2 = 4 ∧ 3 * p.1 + p.2 = 4) ∧
      (∃! p : ℚ × ℚ, p.1 - p.2 = 0 ∧ 3 * p.1 + p.2 = 4)) ∧
    -- and the three together have none
    ¬ ∃ p : ℚ × ℚ, p.1 + p.2 = 4 ∧ p.1 - p.2 = 0 ∧ 3 * p.1 + p.2 = 4 := by
  refine ⟨solvable_iff, ⟨finrank_image, mem_image_iff⟩,
    ⟨⟨(2, 2), by norm_num, ?_⟩, ⟨(0, 4), by norm_num, ?_⟩, ⟨(1, 1), by norm_num, ?_⟩⟩, ?_⟩
  · rintro ⟨x, y⟩ ⟨h, k⟩
    ext <;> simp only at h k ⊢ <;> linarith
  · rintro ⟨x, y⟩ ⟨h, k⟩
    ext <;> simp only at h k ⊢ <;> linarith
  · rintro ⟨x, y⟩ ⟨h, k⟩
    ext <;> simp only at h k ⊢ <;> linarith
  · rintro ⟨⟨x, y⟩, h, k, l⟩
    simp only at h k l
    linarith

end Arche.Developments.NoSolution.Claim4
