import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check05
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
def N : Finset S := {1,t*v,v*t}
def P := H.biUnion (cos N)
def respects (x y : S) : Bool :=
  decide (∀ a ∈ cos N x, ∀ b ∈ cos N y, cos N (a*b) = cos N (x*y))
theorem certificate :
    P = Finset.univ ∧ (classes P N).card = 2 ∧ (classes H (H ∩ N)).card = 2 ∧
    (classes P H).card = 3 ∧ (classes N (H ∩ N)).card = 3 ∧
    matching H N = true ∧ classes H N = classes P N ∧
    respects 1 1 = true ∧ respects t 1 = true ∧ respects 1 t = true ∧ respects t t = true ∧
    H ∩ N = {1} ∧ matching N H = true ∧ classes N H = classes P H ∧
    v*t*v⁻¹ ∉ H ∧ cos H 1 = cos H t ∧ cos H (1*v) ≠ cos H (t*v) := by decide
#print axioms certificate
end Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check05
