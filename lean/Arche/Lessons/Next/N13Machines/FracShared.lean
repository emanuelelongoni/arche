import Arche.Lessons.Next.N13Machines.Shared

/-! Lists of fractions as systems on the positive integers (logic.machines.fractions). -/
namespace Arche.Lessons.Next.N13Machines.FracShared
open Shared

/-- A fraction `a / b`, given by numerator and denominator. -/
abbrev Frac := ℕ × ℕ

/-- One step of a list of fractions: `n` is multiplied by the first `a / b` in the list for which
`a * n / b` is an integer. If there is none, `n` is final. -/
def fracStep (L : List Frac) : Sys ℕ := fun n =>
  (L.find? fun q => decide (q.2 ∣ q.1 * n)).map fun q => q.1 * n / q.2

/-- All numerators and denominators are positive. -/
def Positive (L : List Frac) : Prop := ∀ q ∈ L, 0 < q.1 ∧ 0 < q.2

end Arche.Lessons.Next.N13Machines.FracShared
