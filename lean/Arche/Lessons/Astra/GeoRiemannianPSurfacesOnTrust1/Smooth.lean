import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Smooth
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

theorem exists_phi [FiniteDimensional ℝ E] (ho : IsOpen U) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < φ x ↔ x ∈ U) ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) := by
  obtain ⟨φ,hf,hp,hr⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  have h (x : E) : φ x ∈ Set.Icc (0:ℝ) 1 := hr ⟨x,rfl⟩
  refine ⟨φ,hp,?_,fun x => (h x).1,fun x => (h x).2⟩
  intro x
  rw [←hf,Function.mem_support]
  exact (h x).1.lt_iff_ne.trans ne_comm

theorem radial (ho : IsOpen U) (_hz : (0:E) ∈ U) (hs : StarConvex ℝ 0 U)
    (φ : E → ℝ) (hp : ContDiff ℝ ∞ φ) (he : ∀ x, 0 < φ x ↔ x ∈ U) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0:ℝ)..1, (φ (t • x))⁻¹) U := by
  refine ContDiffOn.parametric_intervalIntegral (n:=⊤)
    (f:=fun x t => (φ (t • x))⁻¹) ho ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact (hp.comp (contDiff_snd.smul contDiff_fst)).contDiffOn.inv fun q hq =>
    ((he _).mpr (hs.smul_mem hq.1 hq.2.1 hq.2.2)).ne'

end Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Smooth
