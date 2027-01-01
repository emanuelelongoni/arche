import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopSierpinskiRestoreTwoPointMaps1.Families
open Set
variable {X : Type*}

def topology (L : Set (Set X)) := ∃ T : TopologicalSpace X, ∀ A, A ∈ L ↔ T.IsOpen A

def tests (L : Set (Set X)) := ∅ ∈ L ∧ univ ∈ L ∧
  ∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L

def dual (L : Set (Set X)) := (fun s => sᶜ) '' L

lemma turn {L : Set (Set X)} (h : tests L) : tests (dual L) := by
  refine ⟨⟨univ,h.2.1,compl_univ⟩,⟨∅,h.1,compl_empty⟩,?_⟩
  rintro _ ⟨A,a,rfl⟩ _ ⟨B,b,rfl⟩
  obtain ⟨u,i⟩ := h.2.2 A a B b
  exact ⟨⟨_,i,compl_inter A B⟩,⟨_,u,compl_union A B⟩⟩

lemma finite_test [Finite X] (L : Set (Set X)) : topology L ↔ tests L := by
  constructor
  · rintro ⟨T,h⟩
    exact ⟨(h _).mpr isOpen_empty,(h _).mpr isOpen_univ,fun A a B b =>
      ⟨(h _).mpr (IsOpen.union ((h A).mp a) ((h B).mp b)),
       (h _).mpr (IsOpen.inter ((h A).mp a) ((h B).mp b))⟩⟩
  · intro h
    have all (S : Set (Set X)) : S ⊆ L → ⋃₀ S ∈ L := by
      induction S, Set.toFinite S using Set.Finite.induction_on with
      | empty => simp [h.1]
      | @insert A S _ _ ih =>
        intro sub
        rw [sUnion_insert]
        exact (h.2.2 A (sub (mem_insert _ _)) _ (ih (subset_insert _ _ |>.trans sub))).1
    exact ⟨{ IsOpen := fun A => A ∈ L
             isOpen_univ := h.2.1
             isOpen_inter := fun A B a b => (h.2.2 A a B b).2
             isOpen_sUnion := fun S hs => all S (fun {_} => hs _) },fun _ => Iff.rfl⟩

theorem certificate [Finite X] (L : Set (Set X)) :
    (topology L ↔ topology (dual L)) ∧ (topology L ↔ tests L) := by
  refine ⟨?_,finite_test L⟩
  rw [finite_test, finite_test]
  refine ⟨turn,fun h => ?_⟩
  simpa [dual,Set.image_image] using turn h
end Arche.Lessons.Astra.ClaimsDevTopSierpinskiRestoreTwoPointMaps1.Families
