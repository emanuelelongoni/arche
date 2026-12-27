import Mathlib
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.Geometry.Manifold.SmoothSingular.MayerVietoris
import TauCeti.Geometry.Manifold.SmoothSingular.Homotopy
import TauCeti.Geometry.Manifold.SmoothSingular.ChainMap

namespace Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Inclusion

open TauCeti CategoryTheory TopologicalSpace
open scoped Manifold ContDiff
noncomputable section

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)

/-- The inclusion induces an isomorphism in every homological degree. -/
def P (U : Opens M) : Prop :=
  QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I U).ι (ModuleCat.of ℝ ℝ))

lemma empty (U : Opens M) [IsEmpty U] : P I U := by
  unfold P
  have := (SSet.isZero_chainComplex (smoothSingularSubcomplex I U : SSet) (ModuleCat.of ℝ ℝ)).isIso
    (SSet.isZero_chainComplex _ (ModuleCat.of ℝ ℝ))
    (SSet.chainComplexMap (smoothSingularSubcomplex I U).ι (ModuleCat.of ℝ ℝ))
  infer_instance

/-- Reverse the chosen contraction to go from the identity to a point. -/
lemma contract (U : Opens M) (c : U) (F : ℝ × U → U)
    (hf : ContMDiff (𝓘(ℝ).prod I) I ∞ F) (h0 : ∀ x, F (0,x) = c) (h1 : ∀ x, F (1,x) = x) :
    P I U := by
  have rev : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      (fun z : ℝ × U => (1-z.1,z.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_contMDiff (ModuleCat.of ℝ ℝ)
    (hf.comp rev) c (by simp [h1]) (by simp [h0])

lemma euclidean (U : Opens M) (e : U ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E) : P I U := by
  apply contract I U (e.symm 0) (fun z => e.symm (z.1 • e z.2))
  · exact e.symm.contMDiff.comp (contMDiff_fst.smul (e.contMDiff.comp contMDiff_snd))
  · simp
  · simp

lemma union (U V : Opens M) (hu : P I U) (hv : P I V) (hi : P I (U ⊓ V)) :
    P I (U ⊔ V) :=
  quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_sup I (ModuleCat.of ℝ ℝ) U V hu hv hi

lemma globalize (h : P I (⊤ : Opens M)) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℝ ℝ)) := by
  let f : M → ↥(⊤ : Opens M) := fun x => ⟨x,trivial⟩
  have hf : ContMDiff I I ∞ f := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact contMDiff_id (I := I)
  exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_homotopy (ModuleCat.of ℝ ℝ)
    hf (contMDiff_subtypeVal (I := I) (U := ⊤)) contMDiff_snd (fun _ => rfl) (fun _ => rfl) h

end
end Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Inclusion
