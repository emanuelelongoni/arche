import Arche.Lessons.CompactSpaces.Ultrafilters
import Arche.Lessons.First.W4Topology.Subnets

set_option autoImplicit false

/-!
# Compactness by ultrafilters, filters and nets

Certificate for `top.filters.compact-tests.proof`. The equivalence with the convergence of
ultrafilters, and an ultrafilter above each family with the finite intersection property, are taken
from `Arche.Lessons.CompactSpaces.Ultrafilters`, the certificate of `top.compact.ultrafilter.proof`.
-/

namespace Arche.Lessons.First.W4Topology.CompactByNets

open Set Arche.FilterNet Touching Nets Subnets
open Arche.Lessons.CompactSpaces.Ultrafilters (Ultra Limits extendFamily criterion)

universe u w z

/-- `top.filters.cluster` for filters: every neighbourhood of `x` meets every set of `F`. -/
def FilterCluster {X : Type u} [TopologicalSpace X] (F : Set (Set X)) (x : X) : Prop :=
  ∀ N, IsNeighbourhood N x → ∀ A ∈ F, (N ∩ A).Nonempty

/-- `top.filters.cluster`: the description by closures. -/
theorem filterCluster_iff {X : Type u} [TopologicalSpace X] (F : Set (Set X)) (x : X) :
    FilterCluster F x ↔ ∀ A ∈ F, x ∈ closure A := by
  constructor
  · exact fun h A hA => (((touching.{u}.1 X A).2 x).1.1).2 fun N hN => h N hN A hA
  · exact fun h N hN A hA => (((touching.{u}.1 X A).2 x).1.1).1 (h A hA) N hN

/-- `top.filters.cluster`: a limit of a proper filter is a cluster point. -/
theorem filterCluster_of_reaches {X : Type u} [TopologicalSpace X] {F : Set (Set X)} {x : X}
    (hF : Proper F) (h : reaches F x) : FilterCluster F x := by
  rintro N ⟨U, hU, hx, hUN⟩ A hA
  exact pointExists hF (hF.1.meet (hF.1.enlarge (h U hU hx) hUN) hA)

/-- The filter of all subsets has no cluster point, so "proper" cannot be left out in (c). -/
theorem no_cluster_of_all {X : Type u} [TopologicalSpace X] (x : X) :
    ¬ FilterCluster (univ : Set (Set X)) x := fun h => by
  obtain ⟨y, -, hy⟩ := h univ ⟨univ, isOpen_univ, mem_univ x, Subset.rfl⟩ ∅ (mem_univ _)
  exact hy

/-- (b) Every ultrafilter converges. -/
def UltrafiltersConverge (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), Ultra U → ∃ x, Limits U x

/-- (c) Every proper filter has a cluster point. -/
def FiltersCluster (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F : Set (Set X), Proper F → ∃ x, FilterCluster F x

/-- (d) Every net with stages in the universe `w` has a cluster point. -/
def NetsCluster (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (I : Type w) [Preorder I] (η : I → X), Stages I → ∃ x, ClusterPoint η x

/-- (e) Every net with stages in the universe `w` has a convergent subnet with stages in the
universe `z`. -/
def SubnetsConverge (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (I : Type w) [Preorder I] (η : I → X), Stages I →
    ∃ (J : Type z) (_ : Preorder J) (ν : J → X) (x : X), Subnet η ν ∧ Converges ν x

variable {X : Type u}

/-- Step 2: finitely many sets of a proper filter have a common point. -/
theorem finite_meet {F : Set (Set X)} (hF : Proper F) {B : Set (Set X)} (hB : B ⊆ F)
    (fin : B.Finite) : (⋂₀ B).Nonempty := by
  refine pointExists hF ?_
  induction B, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨A, hA⟩ := hF.1.someSet
    simpa using hF.1.enlarge hA (subset_univ A)
  | insert _ _ ih =>
    rw [sInter_insert]
    exact hF.1.meet (hB (mem_insert _ _)) (ih ((subset_insert _ _).trans hB))

variable [TopologicalSpace X]

/-- Step 1: (a) and (b) are equivalent, by the cited theorem. -/
theorem compact_iff_ultrafilters : CompactSpace X ↔ UltrafiltersConverge X := criterion

/-- Step 2: (b) implies (c). -/
theorem filters_of_ultrafilters (h : UltrafiltersConverge X) : FiltersCluster X := by
  intro F hF
  obtain ⟨U, hFU, hU⟩ := extendFamily F fun B hB fin => finite_meet hF hB fin
  obtain ⟨x, hx⟩ := h U hU
  refine ⟨x, ?_⟩
  rintro N ⟨V, hV, hxV, hVN⟩ A hA
  have both : N ∩ A ∈ U := hU.1.inter _ (hU.1.up _ (hx V hV hxV) _ hVN) _ (hFU hA)
  by_contra hn
  exact hU.1.empty (not_nonempty_iff_eq_empty.1 hn ▸ both)

/-- Step 3: (c) implies (d), for nets with stages in any universe. -/
theorem nets_of_filters (h : FiltersCluster X) : NetsCluster.{u, w} X := by
  intro I _ η hI
  obtain ⟨x, hx⟩ := h (record η) (recordProper hI η)
  refine ⟨x, fun N hN i => ?_⟩
  obtain ⟨_, hN, j, hj, rfl⟩ := hx N hN {y | ∃ j ≥ i, η j = y} ⟨i, fun j hj => ⟨j, hj, rfl⟩⟩
  exact ⟨j, hj, hN⟩

/-- Step 4: (d) implies (e), by the theorem on subnets. -/
theorem subnets_of_nets (h : NetsCluster.{u, w} X) : SubnetsConverge.{u, w, max w u} X := by
  intro I _ η hI
  obtain ⟨x, hx⟩ := h I η hI
  obtain ⟨J, oJ, ν, hν⟩ := (clusterPoint_iff hI η x).1 hx
  exact ⟨J, oJ, ν, x, hν⟩

/-- Step 4: (e) implies (d), by the theorem on subnets. -/
theorem nets_of_subnets (h : SubnetsConverge.{u, w, z} X) : NetsCluster.{u, w} X := by
  intro I _ η hI
  obtain ⟨J, _, ν, x, hν, hx⟩ := h I η hI
  exact ⟨x, clusterPoint_of_subnet hν hx⟩

omit [TopologicalSpace X] in
/-- Step 5: the finite parts of a family of sets, ordered by inclusion, are a directed set. -/
theorem stages_parts (C : Set (Set X)) : Stages {E : Set (Set X) // E ⊆ C ∧ E.Finite} :=
  ⟨⟨⟨∅, empty_subset _, finite_empty⟩⟩, fun E E' =>
    ⟨⟨E.1 ∪ E'.1, union_subset E.2.1 E'.2.1, E.2.2.union E'.2.2⟩,
      show E.1 ⊆ E.1 ∪ E'.1 from subset_union_left, show E'.1 ⊆ E.1 ∪ E'.1 from subset_union_right⟩⟩

/-- Step 5: if every net has a cluster point, every family of open sets with the union `X` has a
finite part with the union `X`. -/
theorem finite_part (h : NetsCluster.{u, u} X) (C : Set (Set X)) (hC : ∀ U ∈ C, IsOpen U)
    (cover : ⋃₀ C = univ) : ∃ E ⊆ C, E.Finite ∧ ⋃₀ E = univ := by
  by_contra! none
  have out : ∀ E : {E : Set (Set X) // E ⊆ C ∧ E.Finite}, ∃ x, x ∉ ⋃₀ E.1 := fun E =>
    (ne_univ_iff_exists_notMem _).1 (none E.1 E.2.1 E.2.2)
  choose η hη using out
  obtain ⟨x, hx⟩ := h _ η (stages_parts C)
  obtain ⟨U, hU, hxU⟩ : x ∈ ⋃₀ C := cover ▸ mem_univ x
  obtain ⟨E, hE, hEU⟩ := hx U ⟨U, hC U hU, hxU, Subset.rfl⟩
    ⟨{U}, singleton_subset_iff.2 hU, finite_singleton U⟩
  exact hη E ⟨U, (show {U} ⊆ E.1 from hE) rfl, hEU⟩

/-- Compactness, as the text defines it, is Mathlib's `CompactSpace`. -/
theorem compact_iff_finite_part : CompactSpace X ↔ ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) →
    ⋃₀ C = univ → ∃ E ⊆ C, E.Finite ∧ ⋃₀ E = univ := by
  classical
  constructor
  · intro _ C hC cover
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : C => U.1)
      (fun U => hC U.1 U.2) (by rw [← sUnion_eq_iUnion, cover])
    refine ⟨Subtype.val '' (t : Set C), ?_, t.finite_toSet.image _, ?_⟩
    · rintro _ ⟨U, -, rfl⟩
      exact U.2
    · refine univ_subset_iff.1 fun x hx => ?_
      obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.1 (ht hx)
      exact ⟨U.1, ⟨U, hU, rfl⟩, hxU⟩
  · refine fun h => ⟨isCompact_of_finite_subcover fun {ι} V hV cover => ?_⟩
    obtain ⟨E, hE, fin, hEX⟩ := h (range V) (by rintro _ ⟨i, rfl⟩; exact hV i)
      (by rw [sUnion_range]; exact univ_subset_iff.1 cover)
    choose i hi using fun U : E => hE U.2
    have := fin.fintype
    refine ⟨Finset.univ.image i, fun x _ => ?_⟩
    obtain ⟨U, hU, hxU⟩ : x ∈ ⋃₀ E := hEX ▸ mem_univ x
    exact mem_iUnion₂.2 ⟨i ⟨U, hU⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (hi ⟨U, hU⟩).symm ▸ hxU⟩

/-- Step 5: (d) implies (a). Nets with stages in the universe of `X` suffice. -/
theorem compact_of_nets (h : NetsCluster.{u, u} X) : CompactSpace X :=
  compact_iff_finite_part.2 (finite_part h)

/-- Certifies `top.filters.compact-tests.proof`. The first part is the equivalence of (a) to (e),
with all stages in the universe of `X`. The second part says that in a compact space (d) and (e)
hold for nets with stages in any universe. The third says that (e) implies (a) also if the stages of
the subnets are allowed to lie in any universe. -/
theorem compact_tests (X : Type u) [TopologicalSpace X] :
    List.TFAE [CompactSpace X, UltrafiltersConverge X, FiltersCluster X, NetsCluster.{u, u} X,
      SubnetsConverge.{u, u, u} X] ∧
    (CompactSpace X → NetsCluster.{u, w} X ∧ SubnetsConverge.{u, w, max w u} X) ∧
    (SubnetsConverge.{u, u, z} X → CompactSpace X) := by
  refine ⟨?_, fun h => ?_, fun h => compact_of_nets (nets_of_subnets h)⟩
  · tfae_have 1 ↔ 2 := compact_iff_ultrafilters
    tfae_have 2 → 3 := filters_of_ultrafilters
    tfae_have 3 → 4 := nets_of_filters
    tfae_have 4 → 5 := subnets_of_nets
    tfae_have 5 → 4 := nets_of_subnets
    tfae_have 4 → 1 := compact_of_nets
    tfae_finish
  · have d := nets_of_filters.{u, w} (filters_of_ultrafilters (compact_iff_ultrafilters.1 h))
    exact ⟨d, subnets_of_nets d⟩

end Arche.Lessons.First.W4Topology.CompactByNets
