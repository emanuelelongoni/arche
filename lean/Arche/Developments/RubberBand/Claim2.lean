import Mathlib.Data.Set.Lattice.Order

set_option autoImplicit false

namespace Arche.Developments.RubberBand

/-- `M` is the smallest member of the family `F` around `A`: it belongs to `F`, it contains `A`, and it
lies in every member of `F` that contains `A`. -/
def IsSmallestAround {X : Type*} (F : Set (Set X)) (A M : Set X) : Prop :=
  M ∈ F ∧ A ⊆ M ∧ ∀ N ∈ F, A ⊆ N → M ⊆ N

/-- The three properties of a closure operator on the subsets of `X`. -/
structure IsClosure {X : Type*} (c : Set X → Set X) : Prop where
  subset : ∀ A, A ⊆ c A
  mono : ∀ A B, A ⊆ B → c A ⊆ c B
  idem : ∀ A, c (c A) = c A

namespace Claim2

/-- If the whole set and all intersections of members belong to `F`, then the intersection of all
members around `A` is the smallest one. -/
theorem smallest_of_inter {X : Type*} {F : Set (Set X)} (hX : Set.univ ∈ F)
    (hF : ∀ S : Set (Set X), S ⊆ F → S.Nonempty → ⋂₀ S ∈ F) (A : Set X) :
    IsSmallestAround F A (⋂₀ {N | N ∈ F ∧ A ⊆ N}) :=
  ⟨hF _ (fun _ h => h.1) ⟨_, hX, Set.subset_univ A⟩, Set.subset_sInter fun _ h => h.2,
    fun _ hN hA => Set.sInter_subset_of_mem ⟨hN, hA⟩⟩

/-- Claim m2. For a family `F` of subsets of any set `X`, there is a smallest member around every
subset `A` if and only if `X` belongs to `F` and the intersection of every nonempty subfamily of `F`
belongs to `F`. -/
theorem certificate {X : Type*} (F : Set (Set X)) :
    (∀ A : Set X, ∃ M ∈ F, A ⊆ M ∧ ∀ N ∈ F, A ⊆ N → M ⊆ N) ↔
      Set.univ ∈ F ∧ ∀ S : Set (Set X), S ⊆ F → S.Nonempty → ⋂₀ S ∈ F := by
  constructor
  · intro h
    refine ⟨?_, fun S hS _ => ?_⟩
    · obtain ⟨M, hM, hA, -⟩ := h Set.univ
      rwa [Set.univ_subset_iff.1 hA] at hM
    · -- the smallest member around the intersection `D` lies in each set of `S`, so it is `D`
      obtain ⟨M, hM, hA, hmin⟩ := h (⋂₀ S)
      have : M = ⋂₀ S := Set.Subset.antisymm
        (Set.subset_sInter fun C hC => hmin C (hS hC) (Set.sInter_subset_of_mem hC)) hA
      rwa [this] at hM
  · rintro ⟨hX, hF⟩ A
    exact ⟨_, smallest_of_inter hX hF A⟩

end Claim2

end Arche.Developments.RubberBand
