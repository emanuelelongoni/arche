import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Shared words for the inquiry on fixed points

The definitions of `top.fixed.words`.
-/

namespace Arche.Lessons.Next.N14Fixed.Shared

open Filter Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- What starts near `p` stays near `p`. -/
def Stable (T : X → X) (p : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, dist x p < δ → ∀ n : ℕ, dist (T^[n] x) p < ε

/-- What starts near `p` arrives at `p` in the end. -/
def Attracting (T : X → X) (p : X) : Prop :=
  ∃ δ > 0, ∀ x, dist x p < δ → Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p)

/-- What starts near `p`, and not at `p`, has to go away at least once. -/
def Repelling (T : X → X) (p : X) : Prop :=
  ∃ r > 0, ∀ x, x ≠ p → dist x p < r → ∃ n : ℕ, 1 ≤ n ∧ r ≤ dist (T^[n] x) p

end Arche.Lessons.Next.N14Fixed.Shared
