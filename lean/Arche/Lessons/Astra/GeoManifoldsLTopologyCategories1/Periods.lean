import Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Comparison
import Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Boundary
import Mathlib

noncomputable section
open Set TopologicalSpace TauCeti CategoryTheory
open scoped Manifold ContDiff
namespace Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Periods

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

abbrev coeff := ModuleCat.of ℝ ℝ
abbrev chains := (smoothSingularSubcomplex I M : SSet).chainComplex coeff
abbrev hom (k : ℕ) := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℝ) k).obj coeff).obj (TopCat.of M)

def incl (k : ℕ) := SSet.homologyMap (smoothSingularSubcomplex I M).ι coeff k

def cls (k : ℕ) (z : (chains I M).cycles k) : hom M k :=
  incl I M k ((chains I M).homologyπ k z)

def period (k : ℕ) (φ : closedForms I M k) (z : (chains I M).cycles k) :=
  (integrationCochain φ.val.val).hom ((chains I M).iCycles k z)

def pairing (k : ℕ) : deRhamCohomology I M k →ₗ[ℝ] Module.Dual ℝ (hom M k) :=
  ((TopCat.of M).singularCohomologyDualEquiv (k := ℝ) k).toLinearMap.comp (deRhamHom I M k)

theorem eval (k : ℕ) (φ : closedForms I M k) (z : (chains I M).cycles k) :
    pairing I M k (deRhamCohomology.mk I k φ) (cls I M k z) = period I M k φ z := by
  have he := singularKronecker_deRhamHom_mk_apply I M k φ z
  rw [smoothSingularHomologyIso_hom] at he
  unfold pairing
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TopCat.singularCohomologyDualEquiv_apply]
  exact he

variable {M} (C : SmoothGoodCover I (M := M)) [Finite C.Index]
include C

theorem bij (k : ℕ) : Function.Bijective (pairing I M k) :=
  ((TopCat.of M).singularCohomologyDualEquiv (k := ℝ) k).bijective.comp
    ((Comparison.comparisons I C).2 k)

theorem inclusion (k : ℕ) : Function.Bijective (incl I M k) := by
  have h := (Comparison.comparisons I C).1
  have : IsIso (incl I M k) := by
    unfold incl SSet.homologyMap
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

theorem represent (k : ℕ) : Function.Surjective (cls I M k) :=
  (inclusion I C k).2.comp (HomologicalComplex.moduleCat_homologyπ_surjective (chains I M) k)

theorem detects [I.Boundaryless] (k : ℕ) (φ : closedForms I M k) :
    φ.val ∈ exactForms I M k ↔ ∀ z, period I M k φ z = 0 := by
  constructor
  · intro h z
    unfold period
    cases k with
    | zero =>
      have hz : φ.val = 0 := by simpa [exactForms_zero] using h
      rw [hz, Submodule.coe_zero, integrationCochain_zero]
      rfl
    | succ k =>
      rw [exactForms_succ] at h
      obtain ⟨η,hη⟩ := LinearMap.mem_range.mp h
      rw [← hη, ← Boundary.onChains, ModuleCat.hom_comp, LinearMap.comp_apply]
      change (integrationCochain (R := ℝ) η.val).hom
        ((chains I M).d (k+1) k ((chains I M).iCycles (k+1) z)) = 0
      rw [HomologicalComplex.iCycles_d_apply, map_zero]
  · intro h
    rw [← deRhamCohomology.mk_eq_zero_iff]
    apply (bij I C k).1
    rw [map_zero]
    ext y
    obtain ⟨z,rfl⟩ := represent I C k y
    exact (eval I M k φ z).trans (h z)

/-- Prescribe the periods on an arbitrary singular homology basis. -/
theorem prescribe (k : ℕ) {ι : Type*} (b : Module.Basis ι ℝ (hom M k)) (a : ι → ℝ) :
    ∃ φ : closedForms I M k, ∀ i z, cls I M k z = b i → period I M k φ z = a i := by
  obtain ⟨w,hw⟩ := (bij I C k).2 (b.constr ℝ a)
  obtain ⟨φ,rfl⟩ := deRhamCohomology.mk_surjective I k w
  refine ⟨φ,fun i z hz => ?_⟩
  rw [← eval,hw,hz,Module.Basis.constr_basis]

theorem finiteSpaces (k : ℕ) :
    FiniteDimensional ℝ (deRhamCohomology I M k) ∧ FiniteDimensional ℝ (hom M k) ∧
    FiniteDimensional ℝ ((chains I M).homology k) ∧
    FiniteDimensional ℝ (Module.Dual ℝ (hom M k)) := by
  have hd := Comparison.finiteDR I C k
  have hh : FiniteDimensional ℝ (hom M k) := by
    apply ((TopCat.of M).finite_singularCohomology_iff (k := ℝ) k).mp
    exact Module.Finite.of_surjective (deRhamHom I M k) ((Comparison.comparisons I C).2 k).2
  exact ⟨hd,hh,@FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ (incl I M k).hom (inclusion I C k).1 hh,
    Module.Finite.of_surjective _ (bij I C k).2⟩

end Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Periods
