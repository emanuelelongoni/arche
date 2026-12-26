import Mathlib
import Arche.Lessons.Astra.AnaDensityAnalysis2.Shared

open Filter Topology Set
namespace Arche.Lessons.Astra.AnaDensityAnalysis2.Coins

open MeasureTheory
open scoped ENNReal

noncomputable def bits (x : ℝ) (i : ℕ) : Bool := decide (Real.digits x 2 i = 1)

noncomputable def φ (x : ℝ) : ℝ := cantorSetHomeomorphNatToBool.symm (bits x)

lemma measurable_φ : Measurable φ := by
  have hb : Measurable bits := by
    apply Measurable.of_eval
    intro i
    have H : Measurable (fun x : ℝ => ⌊x * (2 : ℝ) ^ (i + 1)⌋₊) := by fun_prop
    exact (measurable_of_countable (fun n : ℕ => decide (Fin.ofNat 2 n = 1))).comp H
  exact measurable_subtypeVal.comp (cantorSetHomeomorphNatToBool.symm.continuous.measurable.comp hb)

lemma inj : InjOn φ (Ico 0 1) := by
  intro x hx y hy he
  have hb : bits x = bits y := cantorSetHomeomorphNatToBool.symm.injective (Subtype.ext he)
  have hd : Real.digits x 2 = Real.digits y 2 := by
    funext i
    have hh := congrFun hb i
    unfold bits at hh
    revert hh
    generalize Real.digits x 2 i = a
    generalize Real.digits y 2 i = b
    fin_cases a <;> fin_cases b <;> decide
  exact (Real.ofDigits_digits (b := 2) (by decide) hx).symm.trans
    ((congrArg Real.ofDigits hd).trans (Real.ofDigits_digits (by decide) hy))

noncomputable def ν : Measure ℝ := (volume.restrict (Ico (0 : ℝ) 1)).map φ

theorem certificate :
    Measurable φ ∧ InjOn φ (Ico 0 1) ∧ IsProbabilityMeasure ν ∧
    (∀ x : ℝ, ν {x} = 0) ∧ volume cantorSet = 0 ∧ ν cantorSet = 1 ∧
    ν ⟂ₘ volume ∧ (∀ h : ℝ → ℝ≥0∞, ν ≠ volume.withDensity h) ∧
    (∀ μ : Measure ℝ, IsFiniteMeasure μ → μ ≪ volume →
      ∃ h : ℝ → ℝ≥0∞, Measurable h ∧ (∀ x, h x < ∞) ∧ μ = volume.withDensity h) := by
  have hnull := Shared.null
  have calcν (A : Set ℝ) (hA : MeasurableSet A) :
      ν A = volume (φ ⁻¹' A ∩ Ico 0 1) := by
    rw [ν, Measure.map_apply measurable_φ hA, Measure.restrict_apply (measurable_φ hA)]
  have inC (x : ℝ) : φ x ∈ cantorSet := (cantorSetHomeomorphNatToBool.symm (bits x)).property
  have full : ν cantorSet = 1 := by
    rw [calcν _ isClosed_cantorSet.measurableSet,
      show φ ⁻¹' cantorSet = univ from eq_univ_of_forall inC]
    simp
  refine ⟨measurable_φ,inj,⟨by rw [calcν _ MeasurableSet.univ]; simp⟩,?_,hnull,full,?_,?_,?_⟩
  · intro x
    rw [calcν _ (measurableSet_singleton x)]
    have hs : (φ ⁻¹' {x} ∩ Ico 0 1).Subsingleton :=
      fun _ ha _ hb => inj ha.2 hb.2 ((show φ _ = x from ha.1).trans (Eq.symm hb.1))
    exact hs.measure_zero volume
  · refine ⟨cantorSetᶜ, isClosed_cantorSet.measurableSet.compl, ?_, by simpa⟩
    rw [calcν _ isClosed_cantorSet.measurableSet.compl,
      show φ ⁻¹' cantorSetᶜ = ∅ by ext x; simp [inC]]
    simp
  · intro h eq
    have zero := withDensity_absolutelyContinuous volume h hnull
    rw [← eq,full] at zero
    exact one_ne_zero zero
  · intro μ _ h
    refine ⟨fun x => ENNReal.ofReal ((μ.rnDeriv volume x).toReal),
      (μ.measurable_rnDeriv volume).ennreal_toReal.ennreal_ofReal, fun _ => ENNReal.ofReal_lt_top, ?_⟩
    refine (μ.withDensity_rnDeriv_eq volume h).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [μ.rnDeriv_lt_top volume] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm

end Arche.Lessons.Astra.AnaDensityAnalysis2.Coins
