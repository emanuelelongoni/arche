import Arche.Lessons.First.W2Structures.Distributive

set_option autoImplicit false

namespace Arche.Developments.EightCases.Claim6
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.OneClass
open Arche.Lessons.First.W2Structures.Distributive
universe u

/-!
Certificate for the claim `m6` of `dev.alg.structures.distributive.eight-cases`, stated in the section
"Cut at one element".

A lattice `L` with its two operations is the algebra `latAlg L`; its congruences are those of
`Arche.Lessons.UniversalAlgebra.Free`. The map from the subsets of a set is the case of the lattice of
all subsets, but it is proved with points, as the page explains it.
-/

/-- The claim `m6`. -/
theorem certificate :
    -- subsets of a set: `X ∩ F` knows `X` inside `F`, `X ∪ F` knows it outside, together they know `X`
    (∀ (S : Type u) (X Y F : Set S), X ∩ F = Y ∩ F → X ∪ F = Y ∪ F → X = Y) ∧
    (∀ (L : Type u) [DistribLattice L] (a : L),
      -- `x ↦ x ∧ a` and `x ↦ x ∨ a` are homomorphisms
      (∃ f g : Hom (latAlg L) (latAlg L), (∀ x : L, f x = (x ⊓ a : L)) ∧ ∀ x : L, g x = (x ⊔ a : L)) ∧
      -- together they are injective
      (∀ x y : L, x ⊓ a = y ⊓ a → x ⊔ a = y ⊔ a → x = y) ∧
      -- if the first alone is injective, `a` is the greatest element
      ((Function.Injective fun x : L => x ⊓ a) → ∀ x : L, x ≤ a) ∧
      -- if the second alone is injective, `a` is the least element
      ((Function.Injective fun x : L => x ⊔ a) → ∀ x : L, a ≤ x)) ∧
    -- a quotient of a distributive lattice is a distributive lattice, with the operations on classes
    ∀ (L : Type u) [DistribLattice L] (α : Cong (latAlg L)),
      ∃ D : DistribLattice α.quotient.carrier,
        @latAlg α.quotient.carrier D.toLattice = α.quotient := by
  refine ⟨fun S X Y F h k => Set.ext fun s => ?_, fun L _ a => ⟨⟨meetHom a, joinHom a, fun _ => rfl,
    fun _ => rfl⟩, fun x y h k => together h k, fun inj x => ?_, fun inj x => ?_⟩,
    fun L _ α => quotient_distributive α⟩
  · have hi := Set.ext_iff.mp h s
    have hu := Set.ext_iff.mp k s
    by_cases hs : s ∈ F
    · simpa [hs] using hi
    · simpa [hs] using hu
  · -- `x ∨ a` and `a` look the same, for both give `a`
    have e : x ⊔ a = a := inj (show (x ⊔ a) ⊓ a = a ⊓ a by
      rw [inf_idem, inf_eq_right.mpr le_sup_right])
    exact sup_eq_right.mp e
  · have e : x ⊓ a = a := inj (show (x ⊓ a) ⊔ a = a ⊔ a by
      rw [sup_idem, sup_eq_right.mpr inf_le_right])
    exact inf_eq_right.mp e

end Arche.Developments.EightCases.Claim6
