import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check04
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

abbrev S := Equiv.Perm (Fin 3)
def t : S := Equiv.swap 0 1
def u : S := Equiv.swap 0 2
def v : S := Equiv.swap 1 2
def H : Finset S := {1,t}
def cos (A : Finset S) (x : S) := A.image (x * ·)
def classes (A B : Finset S) := A.image (cos B)
-- The representative rule is onto its image and has identical equality fibres.
def matching (A B : Finset S) : Bool :=
  decide (∀ x ∈ A, ∀ y ∈ A, cos (A ∩ B) x = cos (A ∩ B) y ↔ cos B x = cos B y)
def K : Finset S := {1,u}
def P := H.biUnion (cos K)

theorem certificate :
    P.card = 4 ∧ u ∈ P ∧ t ∈ P ∧ u*t ∉ P ∧
    matching H K = true ∧
    classes H K = ((classes Finset.univ K).filter fun c => c ∩ H ≠ ∅) ∧
    classes H K = {K, cos K t} ∧ (classes H K).card = 2 ∧
    P = K ∪ cos K t ∧ cos K v = {v,t*v} ∧ cos K v ∩ H = ∅ := by decide
#print axioms certificate
end Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check04
