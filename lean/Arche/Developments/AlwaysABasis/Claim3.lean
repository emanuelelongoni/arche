import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

set_option autoImplicit false

namespace Arche.Developments.AlwaysABasis.Claim3

open Submodule

/-!
Certificate for the claim `m3` of `dev.lin.bases.existence.always-a-basis`, stated in the section
"Can one climb to the top?". Zorn's lemma is not used for it: the claim is what one has to know
before and after one uses the principle.
-/

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The collection of the independent sets that contain `J` and are contained in `A`. -/
def between (J A : Set V) : Set (Set V) :=
  {B | LinearIndepOn K id B ∧ J ⊆ B ∧ B ⊆ A}

/-- A set of vectors is a basis if it is independent and spans the space. -/
def IsBasisSet (B : Set V) : Prop :=
  LinearIndepOn K id B ∧ span K B = ⊤

/-- The claim `m3`. -/
theorem certificate (J A : Set V) (hJ : LinearIndepOn K id J) (hJA : J ⊆ A)
    (hA : span K A = ⊤) :
    -- the collection is not empty
    J ∈ between K J A ∧
    -- the union of a non-empty chain in the collection belongs to the collection
    (∀ C : Set (Set V), C.Nonempty → C ⊆ between K J A →
      (∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S) → ⋃₀ C ∈ between K J A) ∧
    -- a member that is contained in no larger one is a basis
    (∀ B ∈ between K J A, (∀ B' ∈ between K J A, B ⊆ B' → B' = B) → IsBasisSet K B) := by
  refine ⟨⟨hJ, subset_rfl, hJA⟩, ?_, ?_⟩
  · rintro C ⟨S, hS⟩ hC hchain
    refine ⟨linearIndepOn_sUnion_of_directed (fun S hS T hT => ?_) fun T hT => (hC hT).1,
      (hC hS).2.1.trans (Set.subset_sUnion_of_mem hS), Set.sUnion_subset fun T hT => (hC hT).2.2⟩
    rcases hchain S hS T hT with h | h
    · exact ⟨T, hT, h, subset_rfl⟩
    · exact ⟨S, hS, subset_rfl, h⟩
  · rintro B ⟨hB, hJB, hBA⟩ hmax
    refine ⟨hB, ?_⟩
    rw [eq_top_iff, ← hA, span_le]
    intro a ha
    by_contra hn
    have h := hmax (insert a B) ⟨hB.id_insert hn, hJB.trans (Set.subset_insert a B),
      Set.insert_subset ha hBA⟩ (Set.subset_insert a B)
    exact hn (subset_span (h ▸ Set.mem_insert a B))

end Arche.Developments.AlwaysABasis.Claim3
