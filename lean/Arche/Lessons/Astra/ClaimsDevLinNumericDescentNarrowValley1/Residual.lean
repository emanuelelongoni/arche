import Arche.Lessons.Optimisation.Conjugate

namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley1.Residual
open Arche.Lessons.Optimisation.Conjugate
open scoped RealInnerProductSpace

/-- At every reached iterate, including the terminating one, the residual is
already conjugate to all directions preceding the most recent direction.
Writing i + 2 ≤ k avoids truncated subtraction when k is zero or one. -/
theorem certificate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Module.End ℝ E} {b : E} {x r p : ℕ → E} {k : ℕ}
    (sym : A.IsSymmetric) (pos : ∀ v ≠ 0, 0 < ⟪v, A v⟫)
    (run : Run A b x r p) (live : ∀ j < k, r j ≠ 0) :
    ∀ i : ℕ, i + 2 ≤ k → ⟪r k, A (p i)⟫ = 0 := by
  intro i hi
  have earlier := invariant sym pos run (k := i) (fun j hj => live j (by omega))
  have pin : p i ∈ K A b (i + 1) := by
    simpa using (K A b (i + 1)).add_mem (inc (Nat.le_succ i) earlier.diff) earlier.rm
  exact (invariant sym pos run live).orth _ (inc hi (shift pin))

end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley1.Residual
