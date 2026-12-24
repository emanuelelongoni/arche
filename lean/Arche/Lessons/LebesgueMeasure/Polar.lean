import Mathlib

open MeasureTheory Measure Metric Set MeasurableSpace
open scoped ENNReal Pointwise
noncomputable section
namespace Arche.Lessons.LebesgueMeasure.Polar

local notation "R" => Ioi (0 : ℝ)
local notation "n(" E ")" => Module.finrank ℝ E

lemma ray (k : ℕ) (a : R) :
    volumeIoiPow k (Iic a) = ENNReal.ofReal (a.val ^ (k+1) / (k+1)) := by
  have hn : volumeIoiPow k {a} = 0 := by
    apply withDensity_absolutelyContinuous _ _
    rw [comap_subtypeVal_apply measurableSet_Ioi, image_singleton, measure_singleton]
  rw [← measure_congr (Iio_ae_eq_Iic' hn), volumeIoiPow_apply_Iio]

def exhaustion (k : ℕ) : FiniteSpanningSetsIn (volumeIoiPow k) (range Iic) where
  set m := Iic ⟨m + 1, mem_Ioi.2 m.cast_add_one_pos⟩
  set_mem _ := mem_range_self _
  finite _ := by simp [ray]
  spanning := iUnion_eq_univ_iff.2 fun x => ⟨⌊x.val⌋₊, (Nat.lt_floor_add_one x.val).le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- ana.lebesgue.polar.proof. Identify the finite angular measure
even with the outer sphere included in the unit cone. -/
theorem angular {T : Set (sphere (0 : E) 1)} (hT : MeasurableSet T) :
    μ.toSphere univ < ∞ ∧ μ.toSphere T = n(E) * μ (Ioc (0 : ℝ) 1 • (Subtype.val '' T)) := by
  refine ⟨measure_lt_top _ _, ?_⟩
  rw [toSphere_apply' μ hT]
  congr 1
  apply le_antisymm (measure_mono (smul_subset_smul_right Ioo_subset_Ioc_self))
  have sub : Ioc (0 : ℝ) 1 • (Subtype.val '' T) ⊆
      Ioo (0 : ℝ) 1 • (Subtype.val '' T) ∪ sphere (0 : E) 1 := by
    rintro _ ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
    rcases hr.2.eq_or_lt with h | h
    · subst r
      exact Or.inr (by dsimp only; rw [one_smul]; exact θ.property)
    exact Or.inl ⟨r, ⟨hr.1,h⟩, _, ⟨θ,hθ,rfl⟩, rfl⟩
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (by
    rw [μ.addHaar_sphere, add_zero]))

lemma cone {T : Set (sphere (0 : E) 1)} (hT : MeasurableSet T) (a : R) :
    μ (Ioc (0 : ℝ) a.val • (Subtype.val '' T)) =
      μ.toSphere T * volumeIoiPow (n(E) - 1) (Iic a) := by
  have scale : Ioc (0 : ℝ) a.val = a.val • Ioc (0 : ℝ) 1 := by
    simp [LinearOrderedField.smul_Ioc a.property.out]
  have hp : 0 < n(E) := Module.finrank_pos
  rw [scale, smul_assoc, μ.addHaar_smul_of_nonneg a.property.out.le,
    (angular μ hT).2, ray, Nat.sub_add_cancel hp, Nat.cast_pred hp, sub_add_cancel,
    mul_right_comm (n(E) : ℝ≥0∞), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.2 hp).ne']
  exact Nat.cast_nonneg _

lemma product :
    MeasurePreserving (homeomorphUnitSphereProd E) (μ.comap (↑))
      (μ.toSphere.prod (volumeIoiPow (n(E) - 1))) := by
  refine ⟨(homeomorphUnitSphereProd E).measurable, Eq.symm ?_⟩
  refine prod_eq_generateFrom generateFrom_measurableSet
    ((borel_eq_generateFrom_Iic _).symm.trans BorelSpace.measurable_eq.symm)
    isPiSystem_measurableSet isPiSystem_Iic μ.toSphere.toFiniteSpanningSetsIn
    (exhaustion _) fun T hT => forall_mem_range.2 fun a => ?_
  rw [(Homeomorph.measurableEmbedding _).map_apply,
    comap_subtypeVal_apply (measurableSet_singleton _).compl, ← cone μ hT a]
  rw [← image2_smul, image2_image_right, ← Homeomorph.image_symm, image_image,
    ← image_subtype_val_Ioi_Iic, image2_image_left, image2_swap, ← image_prod]
  rfl

/-- ana.lebesgue.polar.proof. Transfer through the punctured space and
integrate first over the sphere. -/
theorem polar {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n(E) - 1)) *
      (∫⁻ θ, f (r • θ.val) ∂μ.toSphere) := by
  let H := homeomorphUnitSphereProd E
  let F := fun p => f (H.symm p).val
  have hF : Measurable F := hf.comp (measurable_subtypeVal.comp H.symm.measurable)
  have he := (product μ).lintegral_comp hF
  have hz : ∀ᵐ x ∂μ, x ∈ ({0}ᶜ : Set E) := by
    rw [ae_iff]; simp
  simp only [F, H, Homeomorph.symm_apply_apply] at he
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
    restrict_eq_self_of_ae_mem hz, lintegral_prod_symm _ hF.aemeasurable,
    volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      hF.lintegral_prod_left'] at he
  rw [he, ← lintegral_subtype_comap measurableSet_Ioi]
  rfl

/-- ana.lebesgue.polar.proof. A radial integrand is constant on each sphere. -/
theorem radial {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f ‖x‖ ∂μ) = (n(E) * μ (ball 0 1)) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n(E) - 1)) * f r := by
  rw [polar μ (f := fun x => f ‖x‖) (hf.comp measurable_norm), ← lintegral_const_mul _ (by fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have eq : (fun θ : sphere (0 : E) 1 => f ‖r • θ.val‖) = fun _ => f r := by
    funext θ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp θ.property,
      mul_one]
  dsimp only
  rw [eq, lintegral_const, toSphere_apply_univ]
  ac_rfl

end Arche.Lessons.LebesgueMeasure.Polar
