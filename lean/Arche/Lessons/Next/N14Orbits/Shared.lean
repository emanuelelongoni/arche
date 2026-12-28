import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Logic.Function.Iterate

/-! Words shared by the certificates on a map that is repeated (lane n14). -/

namespace Arche.Lessons.Next.N14Orbits.Shared

/-- `x` has a tail of length `t` and a cycle of length `p` under `T`: case (b) of `top.orbits.tail-and-cycle`. -/
def TailCycle {X : Type*} (T : X → X) (x : X) (t p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ i j : ℕ, i < j → (T^[i] x = T^[j] x ↔ t ≤ i ∧ p ∣ j - i)

/-- The limit set of `top.orbits.limit-set`. -/
def limitSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) : Set X :=
  {p | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, dist (T^[n] x) p < ε}

/-- Sensitive dependence on the start, `top.orbits.sensitive`. -/
def Sensitive {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ c > 0, ∀ x, ∀ ε > 0, ∃ y, dist x y < ε ∧ ∃ n : ℕ, c ≤ dist (T^[n] x) (T^[n] y)

end Arche.Lessons.Next.N14Orbits.Shared
