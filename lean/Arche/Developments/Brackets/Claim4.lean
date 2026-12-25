import Arche.Lessons.Category.FamilyProducts
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Set.Lattice.Order
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.Brackets.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.families.regroup.brackets`, stated in "A product of nothing".
`FamilyProduct p` is the definition of the text for several factors: for every `S` and all arrows from `S` to
the factors, exactly one arrow from `S` has them as its components. The subsets of `M` are the objects of a
category with one arrow `A → B` if `A ⊆ B`, and none otherwise.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (FamilyProduct)
open Arche.Lessons.Category.FamilyProducts (setProduct)

universe u w

/-- A product of sets in the sense of the text has as many elements as there are families of elements. The
index set has any size. -/
theorem points {I : Type w} {X : I → Type u} {P : Type u} {p : ∀ i, P ⟶ X i} (hP : FamilyProduct p) :
    Function.Bijective fun (z : P) (i : I) => p i z := by
  have test (x : ∀ i, X i) := hP PUnit.{u + 1} fun i => ↾fun _ => x i
  constructor
  · intro y z same
    obtain ⟨_, _, only⟩ := test fun i => p i z
    have hy := only (↾fun _ => y) fun i => ConcreteCategory.hom_ext _ _ fun _ => congrFun same i
    have hz := only (↾fun _ => z) fun i => rfl
    exact types_congr_hom (hy.trans hz.symm) PUnit.unit
  · intro x
    obtain ⟨z, hz, _⟩ := test x
    exact ⟨z PUnit.unit, funext fun i => types_congr_hom (hz i) PUnit.unit⟩

/-- Claim `m4`. Subsets: `P` is a product of the family `A` exactly if it is the intersection, and for the
family without members exactly if it is `M`. Sets: every product of finitely many finite sets, the set of
families of elements included, has as many elements as the product of the numbers says, and for no sets
this is `1`. -/
theorem certificate :
    (∀ {M : Type u} {I : Type w} (A : I → Set M) (P : Set M),
      ((∃ p : ∀ i, P ⟶ A i, FamilyProduct p) ↔ P = ⋂ i, A i) ∧
      (IsEmpty I → ((∃ p : ∀ i, P ⟶ A i, FamilyProduct p) ↔ P = Set.univ))) ∧
    (∀ {I : Type w} [Fintype I] (X : I → Type u) [∀ i, Finite (X i)],
      Nat.card (∀ i, X i) = ∏ i, Nat.card (X i) ∧
      (∀ {P : Type u} {p : ∀ i, P ⟶ X i}, FamilyProduct p → Nat.card P = ∏ i, Nat.card (X i)) ∧
      (IsEmpty I → Nat.card (∀ i, X i) = 1 ∧ ∏ i, Nat.card (X i) = 1 ∧
        ∀ {P : Type u} {p : ∀ i, P ⟶ X i}, FamilyProduct p → Nat.card P = 1)) ∧
    ∀ {I : Type u} (X : I → Type u),
      FamilyProduct (C := Type u) (P := ∀ i, X i) fun i => ↾fun f : ∀ i, X i => f i := by
  have meet {M : Type u} {I : Type w} (A : I → Set M) (P : Set M) :
      (∃ p : ∀ i, P ⟶ A i, FamilyProduct p) ↔ P = ⋂ i, A i := by
    constructor
    · rintro ⟨p, hp⟩
      refine Set.Subset.antisymm (Set.subset_iInter fun i => leOfHom (p i)) ?_
      exact leOfHom (hp (⋂ i, A i) fun i => homOfLE (Set.iInter_subset A i)).choose
    · rintro rfl
      exact ⟨fun i => homOfLE (Set.iInter_subset A i), fun S a =>
        ⟨homOfLE (Set.subset_iInter fun i => leOfHom (a i)), fun _ => Subsingleton.elim _ _,
          fun _ _ => Subsingleton.elim _ _⟩⟩
  refine ⟨fun A P => ⟨meet A P, fun _ => ?_⟩, fun {I} _ X _ => ?_, fun X => setProduct X⟩
  · rw [meet, Set.iInter_of_empty]
  · have count : Nat.card (∀ i, X i) = ∏ i, Nat.card (X i) := Nat.card_pi
    have every {P : Type u} {p : ∀ i, P ⟶ X i} (hP : FamilyProduct p) :
        Nat.card P = ∏ i, Nat.card (X i) :=
      (Nat.card_congr (Equiv.ofBijective _ (points hP))).trans count
    refine ⟨count, every, fun _ => ?_⟩
    have one : ∏ i, Nat.card (X i) = 1 := Fintype.prod_empty _
    exact ⟨count.trans one, one, fun hP => (every hP).trans one⟩

end Arche.Developments.Brackets.Claim4
