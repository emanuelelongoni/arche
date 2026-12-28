import Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Pullback
import Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Extension
import TauCeti.Geometry.Manifold.SmoothSingular.Chains
import Mathlib

open TauCeti CategoryTheory
open scoped Manifold ContDiff
namespace Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Boundary

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {p : ℕ}

theorem onGenerator (σ : SmoothSimplex I M (p+1)) (φ : SmoothForm I M ℝ p) :
    σ.integral (mextDerivₗ I p φ).val = ∑ i : Fin (p+2), (-1:ℝ)^i.val •
      SmoothSimplex.integral ((smoothSingularSubcomplex I M : SSet).δ i σ) φ.val := by
  obtain ⟨U,hU,hsub,g,hg,he⟩ := (Extension.simplex (I := I) σ.val).mp σ.property
  exact Pullback.stokes σ φ (g := g) he (fun x hx =>
    hg.contMDiffAt (hU.mem_nhds (hsub hx)))

/-- Extend the oriented face identity by linearity over the free chain module. -/
theorem onChains (φ : SmoothForm I M ℝ p) :
    ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d (p+1) p ≫
      integrationCochain φ.val = integrationCochain (mextDerivₗ I p φ).val := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp only [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_smul]
  rw [integrationCochain_ιChainComplex, one_smul, onGenerator]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, map_zsmul, integrationCochain_ιChainComplex, one_smul,
    ← Int.cast_smul_eq_zsmul ℝ]
  simp

end Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Boundary
