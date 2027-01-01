import Arche.Lessons.Rings.SequenceRings

-- The five statement carriers edited in the subring ticket, and the pulse at one place.
namespace Arche.SequenceRings
variable (K : Type*) [RCLike K]

example : LinearPart K (limited K) ∧ RingPart (limited K) := limitedClosure K
example : 1 ∉ sparse K ∧ ¬ Internal (sparse K) := sparseIdentity K
example : 1 ∉ fades K ∧ ¬ Internal (fades K) := fadesIdentity K
example : 1 ∈ limited K ∧ Internal (limited K) ∧
    ∀ x ∈ limited K, 1 * x = x ∧ x * 1 = x := limitedIdentity K
example : RingPart (axis K) ∧ (1, 0) ∈ axis K ∧
    (∀ x ∈ axis K, (1, 0) * x = x ∧ x * (1, 0) = x) ∧
    Internal (axis K) ∧ 1 ∉ axis K ∧ (0, 1) ∉ axis K := own K
example (i : ℕ) (e : ℕ → K) :
    {n | pulse K i n ≠ 0} = {i} ∧ (∀ n ≥ i + 1, pulse K i n = 0) ∧
    (∀ n, ‖pulse K i n‖ ≤ 1) ∧ (∀ n, (e * pulse K i) n = if n = i then e i else 0) ∧
    pulse K i ∈ sparse K ∧ pulse K i ∈ fades K ∧ pulse K i ∈ limited K :=
  single K i e

#print axioms limitedClosure
#print axioms sparseIdentity
#print axioms fadesIdentity
#print axioms limitedIdentity
#print axioms own
#print axioms single

end Arche.SequenceRings
