import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Shared
open Set Filter Topology
noncomputable section
variable {n : ℕ} (c : ℝ) (p r : Fin (n+1) → ℝ)
def T (x : ℝ) := c*x + ∑ i, if p i < x then r i else 0
def stop := c*p (Fin.last n) + ∑ i, r i
def places (t : ℝ) := {x | x ∈ Icc 0 (p (Fin.last n)) ∧ T c p r x ≤ t}
def s (t : ℝ) := sSup (places c p r t)
def jump (x : ℝ) := ∑ i, if p i = x then r i else 0
end
end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Shared
