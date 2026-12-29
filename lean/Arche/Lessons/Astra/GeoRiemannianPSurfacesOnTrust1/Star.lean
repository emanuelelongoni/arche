import Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Inverse
import Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Rays
import Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Stretch
import Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Smooth

noncomputable section
open Set
open scoped ContDiff Manifold
namespace Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Star

/-- A global coordinate system on the open set. Only values on C matter in
the forward direction. Both inverse identities and both smoothness statements
are required. -/
def Coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (C : Set M) :=
  ∃ (F : M → E) (G : E → M), ContMDiffOn I 𝓘(ℝ,E) ∞ F C ∧ ContMDiff 𝓘(ℝ,E) I ∞ G ∧
    (∀ x, G x ∈ C) ∧ InvOn G F C univ

theorem compose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {C : Set M}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (ho : IsOpen U) (hz : (0:V) ∈ U) (hs : StarConvex ℝ 0 U)
    (e : V ≃L[ℝ] E) (L : M → V) (P : V → M)
    (hL : ContMDiffOn I 𝓘(ℝ,V) ∞ L C) (hP : ContMDiffOn 𝓘(ℝ,V) I ∞ P U)
    (ml : MapsTo L C U) (mp : MapsTo P U C) (hi : InvOn P L C U) :
    Coordinates I C := by
  obtain ⟨φ,hp,he,_,hb⟩ := Smooth.exists_phi ho
  obtain ⟨F,hf,hbij,hd⟩ := Stretch.stretch ho hz hs φ hp he (Smooth.radial ho hz hs φ hp he)
    (Rays.surjective ho hz hs φ hp he hb)
  obtain ⟨G,hg,mg,ig⟩ := Inverse.smooth ho F hf hbij hd
  refine ⟨e ∘ F ∘ L, P ∘ G ∘ e.symm,
    e.contDiff.contMDiff.comp_contMDiffOn (hf.contMDiffOn.comp hL ml),
    hP.comp_contMDiff (hg.contMDiff.comp e.symm.contDiff.contMDiff) (fun _ => mg _),
    fun _ => mp (mg _),?_,?_⟩
  · intro x hx
    simp only [Function.comp_apply,e.symm_apply_apply,ig.1 (ml hx),hi.1 hx]
  · intro x _
    simp only [Function.comp_apply,hi.2 (mg _),ig.2 (mem_univ _),e.apply_symm_apply]

end Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Star

