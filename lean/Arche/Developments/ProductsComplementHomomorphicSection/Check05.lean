import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check05

set_option maxHeartbeats 2000000

open Equiv
abbrev S := Perm (Fin 3)
def rep (x : S) : S :=
  if Perm.sign x = 1 then Equiv.swap 0 1 * Equiv.swap 1 2 else Equiv.swap 0 1

theorem certificate {G Q : Type*} [Group G] [Group Q] (p : G →* Q)
    (s : Q → G) (hs : ∀ q, p (s q) = q) :
    Function.Injective s ∧ (∀ q, ∃! g, g ∈ Set.range s ∧ p g = q) ∧
    (∀ x : S, Perm.sign (rep x) = Perm.sign x ∧ rep x ≠ 1) ∧
    (∀ x y : S, Perm.sign x = Perm.sign y → rep x = rep y) ∧
    (¬ ∃ H : Subgroup S, (H : Set S) = Set.range rep) ∧ rep 1 ≠ 1 := by
  have bad : ∀ x : S, Perm.sign (rep x) = Perm.sign x ∧ rep x ≠ 1 := by decide
  refine ⟨Function.LeftInverse.injective hs, ?_, bad, ?_, ?_, (bad 1).2⟩
  · intro q
    refine ⟨s q, ⟨⟨q,rfl⟩,hs q⟩, ?_⟩
    rintro _ ⟨⟨y,rfl⟩,hy⟩
    rw [← hy, hs]
  · intro x y h
    unfold rep
    rw [h]
  · rintro ⟨H,h⟩
    have e : (1:S) ∈ (H : Set S) := H.one_mem
    rw [h] at e
    obtain ⟨x,hx⟩ := e
    exact (bad x).2 hx

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check05
