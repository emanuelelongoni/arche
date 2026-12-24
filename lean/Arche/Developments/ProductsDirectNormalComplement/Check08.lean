import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsDirectNormalComplement.Check08

abbrev S := Equiv.Perm (Fin 3)
abbrev t : S := Equiv.swap 0 1
abbrev c : S := finRotate 3
def H : Finset S := {1, t}
def A : Finset S := {1, c, c⁻¹}

abbrev closed (B : Finset S) := (1 : S) ∈ B ∧ ∀ x ∈ B, ∀ y ∈ B, x*y ∈ B ∧ x⁻¹ ∈ B
abbrev normal (B : Finset S) := ∀ g : S, ∀ x ∈ B, g*x*g⁻¹ ∈ B
abbrev meet := ∀ x ∈ H, x ∈ A → x = 1

def r (g : S) : S := if g ∈ A then 1 else t

set_option maxHeartbeats 1500000 in
theorem certificate :
    closed H ∧ closed A ∧ normal A ∧ meet ∧
    (∀ g : S, ∃ n ∈ H, ∃ k ∈ A, n*k = g) ∧
    ¬normal H ∧ ¬(normal H ∧ normal A ∧ meet ∧
      ∀ g : S, ∃ n ∈ H, ∃ k ∈ A, n*k = g) ∧
    (∀ g : S, ∃ k ∈ A, ∃ n ∈ H, k*n = g) ∧
    (∀ g : S, r g ∈ H ∧ (r g = 1 ↔ g ∈ A) ∧ (g ∈ H → r g = g)) ∧
    (∀ x y : S, r (x*y) = r x * r y) ∧
    (Equiv.swap 0 2 : S)*t*(Equiv.swap 0 2)⁻¹ = Equiv.swap 1 2 := by
  have bad : ¬normal H := by unfold normal; decide
  refine ⟨?_,?_,?_,?_,?_,bad,fun p => bad p.1,?_,?_,?_,?_⟩
  all_goals try unfold closed
  all_goals try unfold normal
  all_goals try unfold meet
  repeat' apply And.intro
  all_goals decide

#print axioms certificate
end Arche.Developments.ProductsDirectNormalComplement.Check08
