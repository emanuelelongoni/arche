import Mathlib

namespace Arche.Lessons.Cosets.Statements.ConjugateOfCoset

open scoped Pointwise

variable {G : Type*} [Group G]

def conjugateSet (g : G) (S : Set G) : Set G := MulAut.conj g '' S

/-- Source: grp.cosets.conjugate-of-coset. -/
theorem conjugateOfCoset (S : Set G) (a g : G) :
    conjugateSet g ({a} * S) = {g * a * g⁻¹} * conjugateSet g S ∧
    conjugateSet g (S * {a}) = conjugateSet g S * {g * a * g⁻¹} ∧
    {a} * S = conjugateSet a S * {a} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [conjugateSet, Set.image_mul (MulAut.conj g), Set.image_singleton]
    rfl
  · rw [conjugateSet, Set.image_mul (MulAut.conj g), Set.image_singleton]
    rfl
  · ext x
    constructor
    · intro hx
      obtain ⟨b, hb, s, hs, rfl⟩ := Set.mem_mul.mp hx
      have heq : b = a := Set.mem_singleton_iff.mp hb
      subst b
      exact Set.mem_mul.mpr ⟨_, ⟨s, hs, rfl⟩, a, rfl, by simp⟩
    · intro hx
      obtain ⟨_, ⟨s, hs, rfl⟩, b, hb, rfl⟩ := Set.mem_mul.mp hx
      have heq : b = a := Set.mem_singleton_iff.mp hb
      subst b
      exact Set.mem_mul.mpr ⟨a, rfl, s, hs, by simp⟩

end Arche.Lessons.Cosets.Statements.ConjugateOfCoset
