import Mathlib
import Arche.Lessons.Galois.FalseTower

namespace Arche.Lessons.Astra.ClaimsDevFldEmbeddingsNormalAllOrNone1.Degree

open IntermediateField

/-- Eisenstein at 2 gives the minimal polynomial, hence the degree. -/
theorem degree (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : r ^ n = 2) :
    Module.finrank ℚ ℚ⟮r⟯ = n ∧ minpoly ℚ r = Polynomial.X ^ n - Polynomial.C 2 ∧
      IsIntegral ℚ r := by
  obtain ⟨eq,integral,rank⟩ := Arche.Lessons.Galois.FalseTower.minimal (by omega : 0 < n) hr
  exact ⟨rank,eq,integral⟩

end Arche.Lessons.Astra.ClaimsDevFldEmbeddingsNormalAllOrNone1.Degree
