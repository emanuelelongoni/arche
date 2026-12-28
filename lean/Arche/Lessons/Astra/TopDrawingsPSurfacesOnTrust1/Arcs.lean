import Arche.Lessons.Manifolds.LocalForm
import Arche.Lessons.Manifolds.Transversal
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Arcs
noncomputable section

set_option linter.unusedSectionVars false
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields

universe u
variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]
  [CompactSpace M] {n : ℕ}

open Submanifolds LocalForm Topology
/-- Compactness separates points far apart. Local injectivity handles a
neighbourhood of the diagonal in the square. -/
lemma thicken {P : Type*} [TopologicalSpace P] [LocallyCompactSpace P] {K : Set P}
    (hk : IsCompact K) {f : P → M} (hf : Continuous f) (hi : InjOn f K)
    (hl : ∀ p : P, ∃ U, IsOpen U ∧ p ∈ U ∧ InjOn f U) :
    ∃ U : TopologicalSpace.Opens P, K ⊆ U ∧ IsEmbedding (fun x : U => f x) := by
  let G := {z : P × P | f z.1 = f z.2 → z.1 = z.2}
  have good : K ×ˢ K ⊆ interior G := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases h : f x = f y
    · obtain rfl : x = y := hi hx hy h
      obtain ⟨U,ho,hu,inj⟩ := hl x
      exact mem_of_superset ((ho.prod ho).mem_nhds (show (x,x) ∈ U ×ˢ U from ⟨hu,hu⟩))
        (fun z hz => inj hz.1 hz.2)
    · have hne := (isClosed_eq (hf.comp (continuous_fst (Y := P))) (hf.comp continuous_snd)).isOpen_compl
      exact mem_of_superset (hne.mem_nhds (show (x,y) ∈ _ from h)) (fun z hz e => (hz e).elim)
  obtain ⟨A,B,ha,hb,ka,kb,h⟩ := generalized_tube_lemma hk hk isOpen_interior good
  obtain ⟨C,hc,kc,cs⟩ := exists_compact_between hk (ha.inter hb) (subset_inter ka kb)
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have inj : Injective (fun x : C => f x) := fun x y e => Subtype.ext
    ((show (x.val,y.val) ∈ G from interior_subset (h ⟨(cs x.2).1,(cs y.2).2⟩)) e)
  have he := ((hf.comp (continuous_subtypeVal (p := (· ∈ C)))).isClosedEmbedding inj).isEmbedding
  exact ⟨⟨interior C,isOpen_interior⟩,kc,he.comp (IsEmbedding.inclusion interior_subset)⟩

/-- An edge uses a compact subinterval K of an open parameter domain.
This works for any compact K on which the immersion is injective. -/
lemma extend {P : Type*} [TopologicalSpace P] [ChartedSpace ℝ P]
    [IsManifold 𝓘(ℝ) ∞ P] [LocallyCompactSpace P] {K : Set P}
    (hk : IsCompact K) {f : P → M} (hf : ContMDiff 𝓘(ℝ) I ∞ f) (hi : InjOn f K)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ) I f p)) (dim : Module.finrank ℝ E = 2) :
    ∃ Z : Set M, IsSubmanifold I 1 1 Z ∧ f '' K ⊆ Z := by
  obtain ⟨U,hU,he⟩ := thicken hk hf.continuous hi (fun p => by
    obtain ⟨c,b,hp,_,h⟩ := injective_form hf (hd p)
    refine ⟨c.source,c.open_source,hp,fun x hx y hy eq => ?_⟩
    apply c.toOpenPartialHomeomorph.injOn hx hy
    exact Prod.mk.inj ((h x hx).symm.trans ((congrArg b eq).trans (h y hy))) |>.1)
  let g : U → M := fun x => f x
  have hg : ContMDiff 𝓘(ℝ) I ∞ g := hf.comp contMDiff_subtypeVal
  have hgi (p : U) : Injective (mfderiv 𝓘(ℝ) I g p) := by
    have d := mfderiv_comp p ((hf _).mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (I := 𝓘(ℝ)) (n := ∞) p).mdifferentiableAt (by simp))
    unfold g
    rw [show (fun x : U => f x) = f ∘ Subtype.val from rfl,d]
    exact (hd _).comp (TauCeti.bijective_mfderiv_subtype_val (I := 𝓘(ℝ)) p).1
  refine ⟨range g,?_,?_⟩
  · simpa [dim] using embedding_image hg hgi he
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hU hx⟩,rfl⟩

lemma point (dim : Module.finrank ℝ E = 2) (x : M) : IsSubmanifold I 0 2 {x} := by
  let f : (Fin 0 → ℝ) → M := fun _ => x
  have hf : ContMDiff 𝓘(ℝ, Fin 0 → ℝ) I ∞ f := contMDiff_const
  have hi : Injective f := fun _ _ _ => Subsingleton.elim _ _
  have he := (hf.continuous.isClosedEmbedding hi).isEmbedding
  have h := embedding_image hf (fun p a b _ => @Subsingleton.elim (Fin 0 → ℝ) _ a b) he
  simpa [f,dim] using h

/-- Smooth arc data expressed on an open neighbourhood of the unit interval. -/
def Arc (I : ModelWithCorners ℝ E H) (A : Set M) : Prop :=
  ∃ (U : TopologicalSpace.Opens ℝ) (f : U → M), Icc (0:ℝ) 1 ⊆ U ∧
    ContMDiff 𝓘(ℝ) I ∞ f ∧ (∀ t, Injective (mfderiv 𝓘(ℝ) I f t)) ∧
    InjOn f (Subtype.val ⁻¹' Icc (0:ℝ) 1) ∧ A = f '' (Subtype.val ⁻¹' Icc (0:ℝ) 1)

def Piece (I : ModelWithCorners ℝ E H) (A : Set M) (k : ℕ) : Prop :=
  k ≤ 1 ∧ IsCompact A ∧ ∃ Z : Set M, IsSubmanifold I k (2-k) Z ∧ A ⊆ Z

lemma piece (dim : Module.finrank ℝ E = 2) {A : Set M} (h : Arc I A) : Piece I A 1 := by
  obtain ⟨U,f,hu,hf,hd,hi,rfl⟩ := h
  have hc : IsCompact (Subtype.val ⁻¹' Icc (0:ℝ) 1 : Set U) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
    · exact isCompact_Icc
    · exact fun x hx => ⟨⟨x,hu hx⟩,rfl⟩
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  exact ⟨le_rfl,hc.image hf.continuous,extend hc hf hi hd dim⟩

lemma Arc.image {A : Set M} (h : Arc I A) (d : Diffeomorph I I M M ∞) : Arc I (d '' A) := by
  obtain ⟨U,f,hu,hf,hd,hi,rfl⟩ := h
  refine ⟨U,d ∘ f,hu,d.contMDiff.comp hf,fun p => ?_,fun x hx y hy e => hi hx hy
    (d.injective e),by rw [image_image]; rfl⟩
  rw [mfderiv_comp p ((d.contMDiff _).mdifferentiableAt (by simp))
    ((hf p).mdifferentiableAt (by simp))]
  exact (d.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hd p)


end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Arcs
