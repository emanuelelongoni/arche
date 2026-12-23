import Arche.Lessons.Manifolds.RegularValue
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! A proper map between manifolds of equal dimension over a neighbourhood of a regular value. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.LocalForm Arche.Lessons.Manifolds.RegularValue
namespace Arche.Lessons.Manifolds.Records

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [J.Boundaryless] [T2Space N] {f : M → N}

/-- A partial diffeomorphism on a smaller open set. -/
def cut (Φ : PartialDiffeomorph I J M N ∞) {S : Set M} (hS : IsOpen S) :
    PartialDiffeomorph I J M N ∞ where
  toPartialEquiv := (Φ.toOpenPartialHomeomorph.restrOpen S hS).toPartialEquiv
  open_source := (Φ.toOpenPartialHomeomorph.restrOpen S hS).open_source
  open_target := (Φ.toOpenPartialHomeomorph.restrOpen S hS).open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono fun _ hx => hx.1
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono fun _ hx => hx.1

/-- The sheet `f : W → V` is a diffeomorphism. -/
def Diffeo (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (f : M → N) (W : Set M)
    (V : Set N) : Prop :=
  ∃ Φ : PartialDiffeomorph I J M N ∞, Φ.source = W ∧ Φ.target = V ∧ ∀ x ∈ W, Φ x = f x

lemma Diffeo.derivative {W : Set M} {V : Set N} (h : Diffeo I J f W V) {x : M} (hx : x ∈ W) :
    Bijective (mfderiv I J f x) := by
  obtain ⟨Φ, rfl, rfl, hΦ⟩ := h
  have h1 : f =ᶠ[𝓝 x] Φ := by
    filter_upwards [Φ.open_source.mem_nhds hx] with z hz using (hΦ z hz).symm
  rw [h1.mfderiv_eq]
  have h2 : IsLocalDiffeomorphAt I J ∞ Φ x := ⟨Φ, hx, fun _ _ => rfl⟩
  exact (h2.mfderivToContinuousLinearEquiv (by simp)).bijective

/-- Step 1. The preimage of `y` is finite, and its points have disjoint neighbourhoods that `f`
maps diffeomorphically onto open sets. -/
theorem finitely_many (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hf : ContMDiff I J ∞ f)
    (hp : ∀ K : Set N, IsCompact K → IsCompact (f ⁻¹' K)) {y : N}
    (hy : IsRegularValue I J f y) :
    (f ⁻¹' {y}).Finite ∧ ∃ W : M → Set M, (f ⁻¹' {y}).PairwiseDisjoint W ∧
      ∀ x ∈ f ⁻¹' {y}, x ∈ W x ∧ IsOpen (W x) ∧ Diffeo I J f (W x) (f '' W x) ∧
        IsOpen (f '' W x) := by
  have hb : ∀ x ∈ f ⁻¹' {y}, Bijective (mfderiv I J f x) := fun x hx =>
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (mfderiv I J f x : E →L[ℝ] E').toLinearMap)).2 (hy x hx), hy x hx⟩
  have ex : ∀ x ∈ f ⁻¹' {y}, ∃ S : Set M, x ∈ S ∧ ∃ Φ : PartialDiffeomorph I J M N ∞,
      Φ.source = S ∧ ∀ z ∈ S, Φ z = f z := fun x hx => by
    obtain ⟨Φ, h1, h2⟩ := bijective_form hf (hb x hx)
    exact ⟨Φ.source, h1, Φ, rfl, h2⟩
  choose! S h1 h2 using ex
  have hS : ∀ x ∈ f ⁻¹' {y}, IsOpen (S x) := fun x hx => by
    obtain ⟨Φ, h, -⟩ := h2 x hx; exact h ▸ Φ.open_source
  -- the points are isolated
  have iso : ∀ x ∈ f ⁻¹' {y}, S x ∩ f ⁻¹' {y} = {x} := by
    intro x hx
    obtain ⟨Φ, h, h3⟩ := h2 x hx
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 ⟨h1 x hx, hx⟩)
    refine Φ.injOn (h ▸ hz.1) (h ▸ h1 x hx) ?_
    rw [h3 z hz.1, h3 x (h1 x hx)]
    exact (show f z = y from hz.2).trans (show f x = y from hx).symm
  have hfin : (f ⁻¹' {y}).Finite := by
    obtain ⟨t, ht, hc⟩ := (hp {y} isCompact_singleton).elim_nhds_subcover S
      fun x hx => (hS x hx).mem_nhds (h1 x hx)
    refine t.finite_toSet.subset fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hc hz)
    have h3 : z ∈ ({x} : Set M) := iso x (ht x hx) ▸ ⟨hzx, hz⟩
    exact (mem_singleton_iff.1 h3) ▸ hx
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  refine ⟨hfin, fun x => S x ∩ U x, hdis.mono fun x => inter_subset_right, ?_⟩
  intro x hx
  obtain ⟨Φ, h, h3⟩ := h2 x hx
  let Ψ := cut Φ (hU x).2
  have hs : Ψ.source = S x ∩ U x := by change Φ.source ∩ _ = _; rw [h]
  have hE : EqOn Ψ f (S x ∩ U x) := fun z hz => h3 z hz.1
  have ht : Ψ.target = f '' (S x ∩ U x) := by
    rw [← hE.image_eq, ← hs]; exact Ψ.toPartialEquiv.image_source_eq_target.symm
  exact ⟨⟨h1 x hx, (hU x).1⟩, (hS x hx).inter (hU x).2, ⟨Ψ, hs, ht, hE⟩, ht ▸ Ψ.open_target⟩

/-- `geo.manifolds.records.proof`. The stack of records. -/
theorem records (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hf : ContMDiff I J ∞ f)
    (hp : ∀ K : Set N, IsCompact K → IsCompact (f ⁻¹' K)) :
    (∀ y, IsRegularValue I J f y →
      ∃ (k : ℕ) (x : Fin k → M) (V : Set N) (W : Fin k → Set M),
        Injective x ∧ f ⁻¹' {y} = range x ∧ IsOpen V ∧ y ∈ V ∧
        (∀ i, IsOpen (W i) ∧ x i ∈ W i) ∧ Pairwise (Disjoint on W) ∧ f ⁻¹' V = ⋃ i, W i ∧
        (∀ i, Diffeo I J f (W i) V) ∧
        ∀ v ∈ V, IsRegularValue I J f v ∧ (f ⁻¹' {v}).Finite ∧ (f ⁻¹' {v}).ncard = k) ∧
    IsOpen {y | IsRegularValue I J f y} := by
  have main : ∀ y, IsRegularValue I J f y →
      ∃ (k : ℕ) (x : Fin k → M) (V : Set N) (W : Fin k → Set M),
        Injective x ∧ f ⁻¹' {y} = range x ∧ IsOpen V ∧ y ∈ V ∧
        (∀ i, IsOpen (W i) ∧ x i ∈ W i) ∧ Pairwise (Disjoint on W) ∧ f ⁻¹' V = ⋃ i, W i ∧
        (∀ i, Diffeo I J f (W i) V) ∧
        ∀ v ∈ V, IsRegularValue I J f v ∧ (f ⁻¹' {v}).Finite ∧ (f ⁻¹' {v}).ncard = k := by
    intro y hy
    obtain ⟨hfin, W', hdis, hW'⟩ := finitely_many hdim hf hp hy
    let e := hfin.equivFin
    let x : Fin (Nat.card (f ⁻¹' {y})) → M := fun i => e.symm i
    have hx : ∀ i, x i ∈ f ⁻¹' {y} := fun i => (e.symm i).2
    have hxi : Injective x := Subtype.val_injective.comp e.symm.injective
    have hxr : f ⁻¹' {y} = range x := by
      rw [show x = Subtype.val ∘ e.symm from rfl, range_comp Subtype.val e.symm, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
    -- Step 2
    let A : Set M := (⋃ i, W' (x i))ᶜ
    have hA : IsClosed (f '' A) := by
      have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
      exact (isProperMap_iff_isCompact_preimage.2 ⟨hf.continuous, fun K hK => hp K hK⟩).isClosedMap _
        (isOpen_iUnion fun i => (hW' _ (hx i)).2.1).isClosed_compl
    have hyA : y ∉ f '' A := by
      rintro ⟨z, hz, h⟩
      obtain ⟨i, rfl⟩ := hxr.subset h
      exact hz (mem_iUnion.2 ⟨i, (hW' _ (hx i)).1⟩)
    let V : Set N := (⋂ i, f '' W' (x i)) \ f '' A
    have hV : IsOpen V := (isOpen_iInter_of_finite fun i => (hW' _ (hx i)).2.2.2).sdiff hA
    have hyV : y ∈ V := ⟨mem_iInter.2 fun i => ⟨x i, (hW' _ (hx i)).1, hx i⟩, hyA⟩
    let W : Fin _ → Set M := fun i => W' (x i) ∩ f ⁻¹' V
    have hWo : ∀ i, IsOpen (W i) := fun i =>
      (hW' _ (hx i)).2.1.inter (hV.preimage hf.continuous)
    have hWd : Pairwise (Disjoint on W) := fun i j hij =>
      (hdis (hx i) (hx j) (hxi.ne hij)).mono inter_subset_left inter_subset_left
    have hcov : f ⁻¹' V = ⋃ i, W i := by
      refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun i => inter_subset_right)
      have h1 : z ∉ A := fun h => hz.2 ⟨z, h, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 h1)
      exact mem_iUnion.2 ⟨i, hi, hz⟩
    have hD : ∀ i, Diffeo I J f (W i) V := by
      intro i
      obtain ⟨Φ, h1, h2, h3⟩ := (hW' _ (hx i)).2.2.1
      let Ψ := cut Φ (hV.preimage hf.continuous)
      have hs : Ψ.source = W i := by change Φ.source ∩ _ = _; rw [h1]
      have hE : EqOn Ψ f (W i) := fun z hz => h3 z hz.1
      refine ⟨Ψ, hs, ?_, hE⟩
      rw [← Ψ.toPartialEquiv.image_source_eq_target]
      rw [hs, hE.image_eq]
      refine Subset.antisymm (image_subset_iff.2 inter_subset_right) fun v hv => ?_
      obtain ⟨z, hz, rfl⟩ := mem_iInter.1 hv.1 i
      exact ⟨z, ⟨hz, hv⟩, rfl⟩
    refine ⟨_, x, V, W, hxi, hxr, hV, hyV, fun i => ⟨hWo i, (hW' _ (hx i)).1, ?_⟩, hWd, hcov, hD,
      fun v hv => ⟨fun z hz => ?_, ?_⟩⟩
    · change f (x i) ∈ V; rw [show f (x i) = y from hx i]; exact hyV
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.subset (show f z ∈ V by rwa [hz]))
      exact ((hD i).derivative hi).2
    · -- one preimage in each sheet and no others
      have hinj : ∀ i, InjOn f (W i) := fun i => by
        obtain ⟨Φ, h1, -, h3⟩ := hD i
        intro a ha b hb h
        exact Φ.injOn (h1 ▸ ha) (h1 ▸ hb) (by rw [h3 a ha, h3 b hb, h])
      have hsur : ∀ i, ∃ z ∈ W i, f z = v := fun i => by
        obtain ⟨z, hz, h⟩ := mem_iInter.1 hv.1 i
        exact ⟨z, ⟨hz, by change f z ∈ V; rwa [h]⟩, h⟩
      choose s hs hsv using hsur
      have hsi : Injective s := fun i j h => by
        by_contra hij
        exact disjoint_left.1 (hWd hij) (hs i) (h ▸ hs j)
      have hr : f ⁻¹' {v} = range s := by
        refine Subset.antisymm (fun z hz => ?_) (range_subset_iff.2 hsv)
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.subset (show f z ∈ V by
          rwa [show f z = v from hz]))
        exact ⟨i, hinj i (hs i) hi ((hsv i).trans hz.symm)⟩
      rw [hr]
      refine ⟨finite_range s, ?_⟩
      rw [← image_univ, ncard_image_of_injective _ hsi, ncard_univ, Nat.card_fin]
  refine ⟨main, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
  obtain ⟨_, _, V, _, _, _, hV, hyV, _, _, _, _, h⟩ := main y hy
  exact mem_of_superset (hV.mem_nhds hyV) fun v hv => (h v hv).1

end Arche.Lessons.Manifolds.Records
