import Arche.Lessons.First.W2Structures.Pieces

set_option autoImplicit false

namespace Arche.Developments.EightCases.Claim2
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.OneClass
open Arche.Lessons.First.W2Structures.Products Arche.Lessons.First.W2Structures.Pieces
universe s u v w x

/-!
Certificate for the claim `m2` of `dev.alg.structures.distributive.eight-cases`, stated in the section
"Looking through windows".

Algebras of any signature, homomorphisms, terms and their values are those of
`Arche.Lessons.UniversalAlgebra.Free`; `f.range.alg` is the image of `f` as an algebra. The lattice
`{0, 1}` is `latAlg (Fin 2)`, and `times A B` is the product of two algebras.
-/

/-- The chain `0 < 1 < 2` in the square: `x` goes to (is `x` at least 1?, is `x` equal to 2?). -/
def square : Hom (latAlg (Fin 3)) (times (latAlg (Fin 2)) (latAlg (Fin 2))) where
  toFun := fun x : Fin 3 =>
    ((if 1 ≤ x then 1 else 0 : Fin 2), (if x = 2 then 1 else 0 : Fin 2))
  map_op
    | .meet, a => (by decide : ∀ x y : Fin 3,
        (((if 1 ≤ x ⊓ y then 1 else 0), if x ⊓ y = 2 then 1 else 0) : Fin 2 × Fin 2) =
          ((if 1 ≤ x then 1 else 0) ⊓ (if 1 ≤ y then 1 else 0),
            (if x = 2 then 1 else 0) ⊓ if y = 2 then 1 else 0)) (a (0 : Fin 2)) (a (1 : Fin 2))
    | .join, a => (by decide : ∀ x y : Fin 3,
        (((if 1 ≤ x ⊔ y then 1 else 0), if x ⊔ y = 2 then 1 else 0) : Fin 2 × Fin 2) =
          ((if 1 ≤ x then 1 else 0) ⊔ (if 1 ≤ y then 1 else 0),
            (if x = 2 then 1 else 0) ⊔ if y = 2 then 1 else 0)) (a (0 : Fin 2)) (a (1 : Fin 2))

/-- The claim `m2`. -/
theorem certificate :
    -- if homomorphisms `f i` from `A` together tell any two different elements apart and an equation
    -- between terms holds in the image of each, it holds in `A`
    (∀ (σ : Signature.{s}) (A : Alg.{s, u} σ) (I : Type w) (B : I → Alg.{s, v} σ)
      (f : ∀ i, Hom A (B i)), (∀ a b : A, a ≠ b → ∃ i, f i a ≠ f i b) →
      ∀ (X : Type x) (t t' : Term σ X), (∀ i, Holds (f i).range.alg t t') → Holds A t t') ∧
    -- the chain `0 < 1 < 2` in the square: a lattice homomorphism
    (∃ f : Hom (latAlg (Fin 3)) (times (latAlg (Fin 2)) (latAlg (Fin 2))),
      (∀ x : Fin 3, f x =
        ((if 1 ≤ x then 1 else 0 : Fin 2), (if x = 2 then 1 else 0 : Fin 2))) ∧
      -- that is injective, with both components onto
      Function.Injective f ∧ (Function.Surjective fun x => (f x).1) ∧
      (Function.Surjective fun x => (f x).2) ∧
      -- its image has three elements: only the corner "not at least 1, but equal to 2" is empty
      (Set.range f).ncard = 3 ∧
      ∀ i j : Fin 2, ((i, j) : Fin 2 × Fin 2) ∈ Set.range f ↔ ¬ (i = 0 ∧ j = 1)) ∧
    -- the chain is not isomorphic to a product of two lattices with at least two elements each
    ∀ (P : Type u) (Q : Type v) [Lattice P] [Lattice Q], Nontrivial P → Nontrivial Q →
      ¬ Isomorphic (latAlg (Fin 3)) (times (latAlg P) (latAlg Q)) := by
  have inj : Function.Injective square := by
    exact (by decide : Function.Injective fun x : Fin 3 =>
      (((if 1 ≤ x then 1 else 0), if x = 2 then 1 else 0) : Fin 2 × Fin 2))
  have c3 : Nat.card (latAlg (Fin 3)) = 3 := Nat.card_fin 3
  refine ⟨fun σ A I B f sep X t t' h a => ?_, ⟨square, fun _ => rfl, inj, ?_, ?_, ?_, ?_⟩,
    fun P Q _ _ hP hQ => prime_not_product c3 _ _ hP hQ⟩
  · by_contra ne
    obtain ⟨i, hi⟩ := sep _ _ ne
    -- the two sides are equal in the image, so `f i` does not tell them apart
    let g : Hom A (f i).range.alg :=
      ⟨fun a => ⟨f i a, a, rfl⟩, fun c a => Subtype.ext ((f i).map_op c a)⟩
    have e : g (value a t) = g (value a t') := by
      rw [g.map_value, g.map_value]
      exact h i _
    exact hi (congrArg Subtype.val e)
  · exact (by decide : Function.Surjective fun x : Fin 3 => (if 1 ≤ x then 1 else 0 : Fin 2))
  · exact (by decide : Function.Surjective fun x : Fin 3 => (if x = 2 then 1 else 0 : Fin 2))
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, c3]
  · intro i j
    change (∃ x : Fin 3, (((if 1 ≤ x then 1 else 0), if x = 2 then 1 else 0) : Fin 2 × Fin 2) =
      (i, j)) ↔ _
    revert i j; decide

end Arche.Developments.EightCases.Claim2
