import Mathlib

open Set Filter Topology
namespace Arche.Lessons.CompactSpaces.Tychonoff
open TopologicalSpace
variable {I : Type*} (X : I → Type*) [T : ∀ i, TopologicalSpace (X i)]

def cylinders : Set (Set (∀ i, X i)) :=
  ⋃ i, preimage (fun x : ∀ j, X j => x i) '' {U | IsOpen U}

private theorem generated : Pi.topologicalSpace (Y := X) = generateFrom (cylinders X) := by
  unfold cylinders
  rw [generateFrom_iUnion]
  unfold Pi.topologicalSpace
  congr 1
  funext i
  rw [← induced_generateFrom_eq, generateFrom_setOfPred_isOpen]

def Boxes := (fun f => ⋂₀ f) '' {f : Set (Set (∀ i, X i)) | f.Finite ∧ f ⊆ cylinders X}

variable [∀ i, CompactSpace (X i)]

/-- top.compact.tychonoff.proof-by-a-subbase. Avoid the given cylinders coordinatewise. -/
theorem bySubbase : CompactSpace (∀ i, X i) ∧ IsTopologicalBasis (Boxes X) := by
  refine ⟨compactSpace_generateFrom (generated X) ?_, isTopologicalBasis_of_subbasis (generated X)⟩
  intro C hc cover
  by_contra no
  let p := fun i (x : ∀ j, X j) => x i
  let A := fun i => {U : Set (X i) | IsOpen U ∧ p i ⁻¹' U ∈ C}
  have outside (i : I) : ∃ a : X i, ∀ U ∈ A i, a ∉ U := by
    by_contra! h
    have cv : univ ⊆ ⋃ U ∈ A i, U := fun a _ => by simpa using h a
    obtain ⟨B,hb,fb,cb⟩ := isCompact_univ.elim_finite_subcover_image
      (b := A i) (c := id) (fun _ hu => hu.1) cv
    apply no
    refine ⟨preimage (p i) '' B, image_subset_iff.mpr (fun _ hu => (hb hu).2),
      fb.image _, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨U,hu,hx⟩ := mem_iUnion₂.mp (cb (mem_univ (x i)))
    exact ⟨_,mem_image_of_mem _ hu,hx⟩
  choose x hx using outside
  obtain ⟨W,hw,xw⟩ := (show x ∈ ⋃₀ C by rw [cover]; trivial)
  obtain ⟨i,U,ho,rfl⟩ := mem_iUnion.mp (hc hw)
  exact hx i U ⟨ho,hw⟩ xw

/-- top.compact.tychonoff.proof-by-ultrafilters. Lift coordinate limits through finite boxes. -/
theorem byFilters : CompactSpace (∀ i, X i) ∧ IsTopologicalBasis (Boxes X) := by
  have basis : IsTopologicalBasis (Boxes X) := isTopologicalBasis_of_subbasis (generated X)
  refine ⟨isCompact_univ_iff.mp (isCompact_iff_ultrafilter_le_nhds.mpr ?_),basis⟩
  intro F _
  let p := fun i (x : ∀ j, X j) => x i
  have coord (i : I) : ∃ a : X i, (F.map (p i) : Filter (X i)) ≤ 𝓝 a := by
    obtain ⟨a,_,ha⟩ := isCompact_univ.ultrafilter_le_nhds' (F.map (p i)) (by simp; exact Filter.univ_mem)
    exact ⟨a,ha⟩
  choose x hx using coord
  refine ⟨x,trivial,fun U hu => ?_⟩
  obtain ⟨_,⟨B,⟨fb,hb⟩,rfl⟩,xb,bu⟩ := basis.mem_nhds_iff.mp hu
  apply Filter.mem_of_superset _ bu
  apply (Filter.sInter_mem fb).mpr
  intro W hw
  have xw := mem_sInter.mp xb W hw
  obtain ⟨i,V,ho,rfl⟩ := mem_iUnion.mp (hb hw)
  exact hx i ((show IsOpen V from ho).mem_nhds xw)
end Arche.Lessons.CompactSpaces.Tychonoff
