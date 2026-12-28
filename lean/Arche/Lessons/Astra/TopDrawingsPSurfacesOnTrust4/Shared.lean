import Arche.Lessons.ManifoldForms.Index

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Shared
noncomputable section
open Set
open scoped Manifold ContDiff
open Arche.Lessons.ManifoldForms.Descend Arche.Lessons.ManifoldForms.Index

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- At each critical point the Hessian is nonsingular and the index
is the number of its negative eigenvalues, counted with multiplicity. -/
def Indices (f : M → ℝ) (k : M → ℕ) :=
  ∀ p, Crit (𝓡 2) f p → Nondeg (m := 2) f p (k p)

def points (f : M → ℝ) (k : M → ℕ) (n : ℕ) :=
  {p | Crit (𝓡 2) f p ∧ k p = n}

def number (f : M → ℝ) (k : M → ℕ) (n : ℕ) := Nat.card (points f k n)

/-- Indices zero, one and two mean pits, passes and peaks respectively. -/
def Counts (f : M → ℝ) (k : M → ℕ) (p s q : ℕ) :=
  number f k 0 = p ∧ number f k 1 = s ∧ number f k 2 = q

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Shared
