import Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Periods
import Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Extension
import Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Cube
import Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Descent
import Mathlib

noncomputable section
open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff
namespace Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.DeRham
open Periods

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {ι : Type} [Finite ι] (U : ι → Opens M) (cover : ∀ x, ∃ i, x ∈ U i)
  (good : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens M) : Set M).Nonempty →
    Nonempty (↥(s.inf U) ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E))

/-- The contracting homotopies are data constructed from the given charts. -/
def radial : SmoothGoodCover 𝓘(ℝ,E) (M := M) where
  Index := ι
  openSet := U
  covers := cover
  locallyFinite := locallyFinite_of_finite _
  center s hs h := (Classical.choice (good s hs h)).symm 0
  contract s hs h p :=
    let e := Classical.choice (good s hs h)
    e.symm (p.1 • e p.2)
  smooth s hs h := by
    let e := Classical.choice (good s hs h)
    exact e.symm.contMDiff.comp (contMDiff_fst.smul (e.contMDiff.comp contMDiff_snd))
  at_zero _ _ _ _ := by simp
  at_one _ _ _ _ := by simp
  fixes_center _ _ _ _ := by simp

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "J" => 𝓘(ℝ,E)

include cover good in
theorem certificate (k : ℕ) :
    letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
    Function.Bijective (incl J M k) ∧
    Function.Bijective (pairing J M k) ∧
    (∀ φ z, pairing J M k (deRhamCohomology.mk J k φ) (cls J M k z) = period J M k φ z) ∧
    (∀ φ : closedForms J M k, φ.val ∈ exactForms J M k ↔ ∀ z, period J M k φ z = 0) ∧
    (∀ {α : Type} (b : Module.Basis α ℝ (Periods.hom M k)) (a : α → ℝ),
      ∃ φ : closedForms J M k, ∀ i z, cls J M k z = b i → period J M k φ z = a i) ∧
    FiniteDimensional ℝ (deRhamCohomology J M k) ∧ FiniteDimensional ℝ (Periods.hom M k) ∧
    FiniteDimensional ℝ ((chains J M).homology k) ∧
    FiniteDimensional ℝ (Module.Dual ℝ (Periods.hom M k)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let C := radial U cover good
  let : Finite C.Index := inferInstanceAs (Finite ι)
  exact ⟨Periods.inclusion J C k, bij J C k, Periods.eval J M k, detects J C k,
    fun b a => prescribe J C k b a, finiteSpaces J C k⟩

end Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.DeRham
