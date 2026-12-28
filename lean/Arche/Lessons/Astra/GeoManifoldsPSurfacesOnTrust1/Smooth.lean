import Mathlib

namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Smooth

open Set MeasureTheory
open scoped ContDiff

/-- Compactness provides one neighbourhood of x valid for every time
on the segment. On this tube, the reciprocal is jointly smooth. -/
theorem smooth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : E)
    (hx : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < φ (t • x)) :
    ContDiffAt ℝ ∞ (fun y : E => ∫ t in (0:ℝ)..1, (φ (t • y))⁻¹) x := by
  have h : ContDiff ℝ ∞ (fun p : E × ℝ => φ (p.2 • p.1)) :=
    hφ.comp (contDiff_snd.smul contDiff_fst)
  have sub : ({x} : Set E) ×ˢ Icc (0:ℝ) 1 ⊆ {p : E × ℝ | 0 < φ (p.2 • p.1)} := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    change y = x at hy
    subst y
    exact hx t ht
  obtain ⟨u,v,hu,_,xu,tv,uv⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_lt continuous_const h.continuous) sub
  have hf : ContDiffOn ℝ ∞ (Function.uncurry fun y : E => fun t : ℝ => (φ (t • y))⁻¹)
      (u ×ˢ uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact h.contDiffOn.inv (fun p hp => (show 0 < φ (p.2 • p.1) from
      uv (show p ∈ u ×ˢ v from ⟨hp.1,tv hp.2⟩)).ne')
  exact (hf.parametric_intervalIntegral (μ := volume) hu).contDiffAt
    (hu.mem_nhds (xu (mem_singleton x)))

end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Smooth
