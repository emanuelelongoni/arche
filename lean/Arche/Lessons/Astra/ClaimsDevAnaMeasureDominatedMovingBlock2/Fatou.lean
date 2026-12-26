import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Fatou

open MeasureTheory
open scoped ENNReal

noncomputable def block (a b : ℝ) (c : ℝ≥0∞) := (Ioo a b).indicator (fun _ => c)

private lemma area (a : ℝ) (c : ℝ≥0∞) :
    (∫⁻ x, block a (a+1) c x) = c := by
  rw [block, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
  simp

theorem certificate :
    (∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : ℕ → X → ℝ≥0∞)
       (f : X → ℝ≥0∞), (∀ n, Measurable (F n)) →
       (∀ n, (∫⁻ x, F n x ∂μ) = 5) →
       (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
       (∫⁻ x, f x ∂μ) ≤ 5) ∧
    ∀ a : ℝ≥0∞, a ≤ 5 →
      ∃ (F : ℕ → ℝ → ℝ≥0∞) (f : ℝ → ℝ≥0∞),
      (∀ n, Measurable (F n)) ∧ (∀ n, (∫⁻ x, F n x) = 5) ∧
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧ (∫⁻ x, f x) = a := by
  constructor
  · intro X _ μ F f hm h5 ht
    have e : f = fun x => liminf (fun n => F n x) atTop :=
      funext fun x => (ht x).liminf_eq.symm
    rw [e]
    refine (lintegral_liminf_le hm).trans ?_
    simp [h5]
  · intro a ha
    let f := block 0 (0+1) a
    have hf : Measurable f := measurable_const.indicator measurableSet_Ioo
    have hi : (∫⁻ x, f x) = a := area 0 a
    refine ⟨fun n x => f x + block n (n+1) (5-a) x, f,
      fun n => hf.add (measurable_const.indicator measurableSet_Ioo), ?_, ?_, hi⟩
    · intro n
      rw [lintegral_add_left hf, hi, area, add_tsub_cancel_of_le ha]
    · intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)]
        with n hn
      simp [block, indicator_of_notMem (show x ∉ Ioo (n:ℝ) (n+1) from fun h => hn.not_gt h.1)]

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Fatou
