import Mathlib.Data.Fintype.Basic

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check07

set_option maxHeartbeats 2000000

def Complements (a b : ℤ) :=
  (∀ x y : ℤ, ∃ k j : ℤ, x = 2*k + a*j ∧ y = 3*k + b*j) ∧
  (∀ k j : ℤ, 2*k = a*j → 3*k = b*j → k = 0)

theorem certificate :
    Complements 1 1 ∧ Complements 1 2 ∧ Complements 3 4 ∧
    ¬ Complements 2 2 ∧ ¬ Complements 0 1 ∧ ¬ Complements 1 0 ∧
    ¬ Complements 2 3 ∧
    (∀ x y : ℤ, 3*x-2*y = 0 ↔ ∃ k : ℤ, x = 2*k ∧ y = 3*k) ∧
    (∀ z : ℤ, ∃ x y : ℤ, 3*x-2*y = z) ∧
    (¬ ∃ j : ℤ, 1 = 3*j ∧ 1 = 4*j) ∧
    (∀ k j : ℤ, 2*k = 0*j → 3*k = j → k = 0) := by
  suffices h : Complements 1 1 ∧ Complements 1 2 ∧ Complements 3 4 ∧
      ¬ Complements 2 2 ∧ ¬ Complements 0 1 ∧ ¬ Complements 1 0 ∧ ¬ Complements 2 3 by
    obtain ⟨a,b,c,d,e,f,g⟩ := h
    refine ⟨a,b,c,d,e,f,g,?_,fun z => ⟨z,z,by omega⟩,by rintro ⟨j,hj⟩; omega,by intros; omega⟩
    intro x y
    constructor
    · intro hxy
      exact ⟨y-x,by omega,by omega⟩
    · rintro ⟨k,hx,hy⟩
      omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨y-x, 3*x-2*y, by omega, by omega⟩
  · intros; omega
  · intro x y
    exact ⟨2*x-y, 2*y-3*x, by omega, by omega⟩
  · intros; omega
  · intro x y
    exact ⟨3*y-4*x, 3*x-2*y, by omega, by omega⟩
  · intros; omega
  all_goals
    intro h
    obtain ⟨k,j,hx,hy⟩ := h.1 1 1
    omega

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check07
