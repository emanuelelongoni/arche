import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsComplementTransversalSubgroup.Check08

set_option maxHeartbeats 2000000

abbrev S := Equiv.Perm (Fin 4)
def t : S := Equiv.swap 0 1
def u : S := Equiv.swap 1 2
def c := t*u
def r := finRotate 4
def d : S := t * Equiv.swap 2 3
def V : Finset S := {1,d, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}
def F : Finset S := {1,t,u,Equiv.swap 0 2,c,c*c}

theorem certificate :
    Fintype.card S = 24 ∧ Fintype.card (alternatingGroup (Fin 4)) = 12 ∧
    t ∉ alternatingGroup (Fin 4) ∧ d ∈ alternatingGroup (Fin 4) ∧
    (∀ g : S, g ∈ alternatingGroup (Fin 4) ∨ g*t ∈ alternatingGroup (Fin 4)) ∧
    t*t = 1 ∧ t ≠ 1 ∧ d*d = 1 ∧ d ≠ 1 ∧
    V.card = 4 ∧ r*r ∈ V ∧ r*r ≠ 1 ∧
    F.card = 6 ∧ (∀ g : S, g ∈ F ↔ g 3 = 3) ∧
    (∀ v ∈ V, v 3 = 3 → v = 1) ∧
    ((V ×ˢ F).image (fun p => p.1*p.2)).card = 24 ∧
    c*c*c = 1 ∧ ((V ×ˢ ({1,c,c*c} : Finset S)).image (fun p => p.1*p.2)).card = 12 := by
  refine ⟨by rw [Fintype.card_perm, Fintype.card_fin]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_alternatingGroup, Fintype.card_fin]; rfl
  · simp [t, Equiv.Perm.mem_alternatingGroup]
  · simp [d, t, Equiv.Perm.mem_alternatingGroup]
  · intro g
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
    · exact Or.inl (Equiv.Perm.mem_alternatingGroup.mpr h)
    · right
      simp [Equiv.Perm.mem_alternatingGroup, t, h]
  · decide

#print axioms certificate
end Arche.Developments.ProductsComplementTransversalSubgroup.Check08
