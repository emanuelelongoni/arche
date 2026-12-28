import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern2.Price

def triangles (n : ℕ) := 2*n^2

/-- On similar grids the longest side is a fixed multiple of 1/n. -/
theorem certificate (C : ℝ) (start : C/10 = 0.04) :
    (∀ n : ℕ, 0 < n → (C/n = 0.005 ↔ n = 80)) ∧
    (∀ n : ℕ, 0 < n → (C/n ≤ 0.005 ↔ 80 ≤ n)) ∧
    triangles 80 = 64 * triangles 10 := by
  refine ⟨?_,?_,by decide⟩
  · intro n hn
    rw [div_eq_iff (by positivity : (n : ℝ) ≠ 0), ← Nat.cast_inj (R := ℝ) (m := n)]
    norm_num
    constructor <;> intro <;> linarith
  intro n hn
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
  have e : (80:ℝ) ≤ n ↔ 80 ≤ n := by exact_mod_cast Iff.rfl
  rw [← e]
  constructor <;> intro <;> linarith

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern2.Price
