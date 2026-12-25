import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap

set_option autoImplicit false

namespace Arche.Developments.DoublingForEver

/-- The series without its first term: from `a₀, a₁, a₂, …` to `a₁, a₂, a₃, …`. -/
def shift {K : Type*} (a : ℕ → K) : ℕ → K := fun n => a (n + 1)

/-- A method for giving numbers to series `a₀ + a₁ + a₂ + ⋯` over a field `K` (for the reading `ℝ` or
`ℂ`), written by their terms: a linear subspace `V` of all sequences (the series that get a number)
and a linear map `m` from `V` to the numbers. A series is in `V` exactly when the series without its
first term is, and then its number is the first term plus the number of the rest. -/
structure Method (K : Type*) [Field K] where
  /-- The series to which the method gives a number. -/
  V : Submodule K (ℕ → K)
  /-- The number that a series of `V` gets. -/
  m : V →ₗ[K] K
  /-- One may take away a first term, or put one in front, without leaving `V`. -/
  shift_mem : ∀ a : ℕ → K, a ∈ V ↔ shift a ∈ V
  /-- The number of a series is its first term plus the number of the rest. -/
  map_eq : ∀ (a : ℕ → K) (h : a ∈ V), m ⟨a, h⟩ = a 0 + m ⟨shift a, (shift_mem a).1 h⟩

namespace Method

variable {K : Type*} [Field K]

/-- `M.Gives a s`: the method `M` gives the number `s` to the series with the terms `a`. -/
def Gives (M : Method K) (a : ℕ → K) (s : K) : Prop := ∃ h : a ∈ M.V, M.m ⟨a, h⟩ = s

end Method

end Arche.Developments.DoublingForEver
