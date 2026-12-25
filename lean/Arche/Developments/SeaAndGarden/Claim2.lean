import Arche.Lessons.First.G1Between.Partition

set_option autoImplicit false

namespace Arche.Developments.SeaAndGarden.Claim2

open Arche.Lessons.First.G1Between.Partition

/-!
Certificate for the claim `m2` of `dev.geo.between.wall.sea-and-garden`, stated in the section
"Paint every point". The space `X` is any affine space over any ordered field `K`. Segments and
convex sets are those of the certificate of `geo.between.partition`.
-/

section
variable (K : Type*) {V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  [AddTorsor V X]

/-- The sets among which one looks for the red set: the convex sets that contain `A` and have no
common point with `B`. -/
def Red (A B : Set X) : Set (Set X) := {C | IsConvex K C ∧ A ⊆ C ∧ C ∩ B = ∅}

/-- `C` cannot be made larger: it is one of these sets, and it lies in no larger one. -/
def IsMaximal (A B C : Set X) : Prop := C ∈ Red K A B ∧ ∀ C' ∈ Red K A B, C ⊆ C' → C' = C

/-- The union of a chain that is not empty. -/
theorem union_mem {A B : Set X} {c : Set (Set X)} (hc : c ⊆ Red K A B) (hne : c.Nonempty)
    (hchain : IsChain (· ⊆ ·) c) : ⋃₀ c ∈ Red K A B := by
  refine ⟨?_, ?_, ?_⟩
  · -- two points of the union lie already in one of the sets
    rintro P ⟨S, hS, hP⟩ Q ⟨T, hT, hQ⟩
    rcases hchain.total hS hT with h | h
    · exact ((hc hT).1 P (h hP) Q hQ).trans (Set.subset_sUnion_of_mem hT)
    · exact ((hc hS).1 P hP Q (h hQ)).trans (Set.subset_sUnion_of_mem hS)
  · obtain ⟨S, hS⟩ := hne
    exact (hc hS).2.1.trans (Set.subset_sUnion_of_mem hS)
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro P ⟨⟨S, hS, hP⟩, hB⟩
    exact Set.eq_empty_iff_forall_notMem.1 (hc hS).2.2 P ⟨hP, hB⟩

end

/-- The claim `m2`. -/
theorem certificate (K V X : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V X] (A B : Set X) :
    -- the union of a chain of such sets, not empty, is such a set
    (∀ c : Set (Set X), c ⊆ Red K A B → c.Nonempty → IsChain (· ⊆ ·) c → ⋃₀ c ∈ Red K A B) ∧
    -- if `A` is convex and has no common point with `B`, there is a maximal such set
    (IsConvex K A → A ∩ B = ∅ → ∃ C, IsMaximal K A B C) ∧
    -- if `C` is maximal and not empty, each point `P` outside `C` has a point `D` of `C` such that
    -- the segment `[P, D]` meets `B`
    ∀ C, IsMaximal K A B C → C.Nonempty → ∀ P, P ∉ C → ∃ D ∈ C, (seg K P D ∩ B).Nonempty := by
  refine ⟨fun c => union_mem K, fun hA hAB => ?_, fun C ⟨hC, hmax⟩ hne P hP => ?_⟩
  · obtain ⟨C, hC, hmax⟩ := step1 hA hAB
    exact ⟨C, hC, fun C' h => hmax C' h.1 h.2.1 h.2.2⟩
  · exact step2 hC.1 hC.2.1 hne (fun C' h1 h2 h3 => hmax C' ⟨h1, h2, h3⟩) hP

end Arche.Developments.SeaAndGarden.Claim2
