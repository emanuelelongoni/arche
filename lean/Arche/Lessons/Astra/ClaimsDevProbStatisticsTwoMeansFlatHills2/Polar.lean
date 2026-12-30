import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared

/-! Polar integration in three dimensions, retaining the angular variable. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Polar

open MeasureTheory hiding pdf
open ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared
variable {d : ℕ}


abbrev S := sphere (0 : V 3) 1
abbrev P := Ioi (0 : ℝ)
def radial (H : V 3 → ℝ) (v : S) (r : ℝ) := r ^ 2 * H (r • v.val)

lemma ray (g : ℝ → ℝ)
    (hi : Integrable (fun r : P => g r.val) (.volumeIoiPow 2)) :
    IntegrableOn (fun r => r ^ 2 * g r) (Ioi 0) ∧
    (∫ r : P, g r.val ∂.volumeIoiPow 2) = ∫ r in Ioi (0 : ℝ), r ^ 2 * g r := by
  have hm : Measurable (fun r : P => ENNReal.ofReal (r.val ^ 2)) := by fun_prop
  have ht : ∀ᵐ r : P ∂(volume.comap Subtype.val), ENNReal.ofReal (r.val ^ 2) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' hm ht] at hi
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul hm ht,
    integrableOn_iff_comap_subtypeVal measurableSet_Ioi,
    ← integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ 2 * g r)]
  simp only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at hi ⊢
  exact ⟨hi, trivial⟩

lemma polar {H : V 3 → ℝ} (h : Integrable H) :
    (∀ᵐ v ∂(volume : Measure (V 3)).toSphere, IntegrableOn (radial H v) (Ioi 0)) ∧
    Integrable (fun v => ∫ r in Ioi (0 : ℝ), radial H v r) (volume : Measure (V 3)).toSphere ∧
    (∫ x, H x) = ∫ v, ∫ r in Ioi (0 : ℝ), radial H v r ∂volume ∂(volume : Measure (V 3)).toSphere := by
  let f := fun p : S × P => H (p.2.val • p.1.val)
  let μ := (volume : Measure (V 3)).toSphere
  have mp : MeasurePreserving (homeomorphUnitSphereProd (V 3)) ((volume : Measure (V 3)).comap (Subtype.val : ({0}ᶜ : Set (V 3)) → V 3))
      (μ.prod (.volumeIoiPow 2)) := by
    simpa [V, μ] using (volume : Measure (V 3)).measurePreserving_homeomorphUnitSphereProd
  have eq : f ∘ homeomorphUnitSphereProd (V 3) =
      fun z : ({0}ᶜ : Set (V 3)) => H z.val := by
    funext z
    simp only [Function.comp_apply, f, ← homeomorphUnitSphereProd_symm_apply_coe,
      Homeomorph.symm_apply_apply]
  have hi : Integrable f (μ.prod (.volumeIoiPow 2)) := by
    rw [← mp.integrable_comp_emb (Homeomorph.measurableEmbedding _), eq]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp h.integrableOn
  have he : (∫ x, H x) = ∫ v, ∫ r, f (v,r) ∂.volumeIoiPow 2 ∂μ := by
    rw [← integral_prod f hi, ← mp.integral_comp (Homeomorph.measurableEmbedding _) f]
    change _ = ∫ x, (f ∘ homeomorphUnitSphereProd (V 3)) x ∂_
    rw [eq, integral_subtype_comap (measurableSet_singleton _).compl H, restrict_compl_singleton]
  have hx : ∀ᵐ v ∂μ, IntegrableOn (radial H v) (Ioi 0) ∧
      (∫ r, f (v,r) ∂.volumeIoiPow 2) = ∫ r in Ioi (0 : ℝ), radial H v r :=
    hi.prod_right_ae.mono fun v hv => ray (fun r => H (r • v.val)) hv
  have hv := hx.mono fun _ hy => hy.2
  exact ⟨hx.mono fun _ hy => hy.1, hi.integral_prod_left.congr hv, he.trans (integral_congr_ae hv)⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Polar
