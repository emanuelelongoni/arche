import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Push
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Arcs

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Crossings
noncomputable section

set_option linter.unusedSectionVars false
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Arche.Lessons.Manifolds.Flow
universe u
variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]
  [CompactSpace M] {n : ℕ}

open Fields Arcs Push Submanifolds SubmanifoldStructure Transversal
variable [SecondCountableTopology M] {A B : Set M} {k l : ℕ}

lemma isolated {V K P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace K] [TopologicalSpace P] [ChartedSpace K P]
    {J : ModelWithCorners ℝ V K} {Z : Set P} {c : ℕ} (h : IsSubmanifold J 0 c Z) :
    IsDiscrete Z := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨b,hb,ha⟩ := h p hp
  refine ⟨b.source,b.open_source,Subset.antisymm (fun q hq => ?_)
    (singleton_subset_iff.mpr ⟨hb,hp⟩)⟩
  apply b.toOpenPartialHomeomorph.injOn hq.1 hb
  exact Prod.ext (Subsingleton.elim _ _) (((ha q hq.1).mp hq.2).trans ((ha p hb).mp hp).symm)

/-- In dimension one, transversality in a surface means distinct tangent
lines. Use their spanning property to avoid choosing either orientation. -/
def Cross (I : ModelWithCorners ℝ E H) (h : M → M) (A B : Set M) : Prop :=
  ∃ Y Z : Set M, IsSubmanifold I 1 1 Y ∧ IsSubmanifold I 1 1 Z ∧ A ⊆ Y ∧ B ⊆ Z ∧
    ∀ p ∈ A, h p ∈ B → ∀ u : TangentSpace I (h p), ∃ v ∈ TangentVectors I Y p,
      ∃ w ∈ TangentVectors I Z (h p), u = mfderiv I I h p v + w

def GoodPair (I : ModelWithCorners ℝ E H) (h : M → M) (A B : Set M) (k l : ℕ) : Prop :=
  (h '' A ∩ B).Finite ∧ ((h '' A ∩ B).Nonempty → k = 1 ∧ l = 1 ∧ Cross I h A B)

variable {h : Params n → M → M} {r : ℝ}

theorem pair_good (hh : ContMDiff (𝓘(ℝ, Params n).prod I) I ∞ (fun z : Params n × M => h z.1 z.2))
    (hr : 0 < r) (sub : ∀ s ∈ Metric.ball (0 : Params n) r, ∀ p,
      Surjective (mfderiv 𝓘(ℝ, Params n) I (fun t => h t p) s))
    (a : Piece I A k) (b : Piece I B l) :
    ∀ᵐ s ∂volume, s ∈ Metric.ball (0 : Params n) r → GoodPair I (h s) A B k l := by
  obtain ⟨hk,ca,Y,hY,ay⟩ := a
  obtain ⟨hl,cb,Z,hZ,bz⟩ := b
  let _ := charted hY
  have := isManifold hY
  have inc := inclusion_smooth hY
  have gen := generic hh hr sub inc hZ
  unfold Generic at gen
  filter_upwards [gen] with s hs
  intro sb
  have sm : ContMDiff I I ∞ (h s) := hh.comp (contMDiff_const.prodMk contMDiff_id)
  let f : Y → M := h s ∘ Subtype.val
  obtain ⟨hm,hd,_⟩ := Transversal.preimage (sm.comp inc) hZ (hs sb)
  rw [Module.finrank_fin_fun,show k - (2-l) = 0 by omega] at hm
  let C := (Subtype.val ⁻¹' A : Set Y)
  have hc : IsCompact C := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
    · exact ca
    exact fun x hx => ⟨⟨x,ay hx⟩,rfl⟩
  have hc' := hc.inter_right (cb.isClosed.preimage (sm.comp inc).continuous)
  have sub' : C ∩ f ⁻¹' B ⊆ f ⁻¹' Z := fun _ h => bz h.2
  refine ⟨((hc'.finite ((isolated hm).mono sub')).image f).subset ?_,?_⟩
  · rintro _ ⟨⟨p,hp,rfl⟩,hb⟩
    exact ⟨⟨p,ay hp⟩,⟨hp,hb⟩,rfl⟩
  rintro ⟨_,⟨p,hp,rfl⟩,hb⟩
  have bound := hd ⟨⟨p,ay hp⟩,bz hb⟩
  rw [Module.finrank_fin_fun] at bound
  obtain rfl : k = 1 := by omega
  obtain rfl : l = 1 := by omega
  refine ⟨rfl,rfl,Y,Z,hY,hZ,ay,bz,fun q hq hq' u => ?_⟩
  let y : Y := ⟨q,ay hq⟩
  obtain ⟨v,w,hw,e⟩ := hs sb y (bz hq') u
  refine ⟨_,inclusion_tangent hY y v,w,hw,?_⟩
  exact e.trans (congrArg (· + w) (mfderiv_comp_apply y
    ((sm _).mdifferentiableAt (by simp)) ((inc y).mdifferentiableAt (by simp)) v))


end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Crossings
