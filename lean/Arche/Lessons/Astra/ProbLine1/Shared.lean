import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ProbLine1.Shared
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first and second moments of the error, tested against arbitrary vectors.
Testing on basis vectors recovers the individual coordinate conditions. -/
structure Errors (P : Measure Ω) (σ : ℝ) (ε : Ω → E) : Prop where
  l2 : MemLp ε 2 P
  mean : ∀ a : E, (∫ ω, ⟪a, ε ω⟫ ∂P) = 0
  second : ∀ a b : E, (∫ ω, ⟪a, ε ω⟫ * ⟪b, ε ω⟫ ∂P) = σ^2 * ⟪a,b⟫

abbrev space (k : ℕ) := EuclideanSpace ℝ (Fin k)
def chi (k : ℕ) : Measure ℝ :=
  (stdGaussian (space k)).map fun z => ‖z‖^2

def student (k : ℕ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (chi k)).map fun p => p.1 / Real.sqrt (p.2 / k)

def fisher (j k : ℕ) : Measure ℝ :=
  ((chi j).prod (chi k)).map fun p => (p.1 / j) / (p.2 / k)

end Arche.Lessons.Astra.ProbLine1.Shared

