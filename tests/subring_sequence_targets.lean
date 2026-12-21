import Arche.Lessons.Rings.SequenceRings

-- The five statement carriers edited in the subring ticket.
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

#check classify ℝ
#check classify ℂ
#check pairs ℝ
#check pairs ℂ
#print axioms limitedClosure
#print axioms sparseIdentity
#print axioms fadesIdentity
#print axioms limitedIdentity
#print axioms own

end Arche.SequenceRings
