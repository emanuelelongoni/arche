import Mathlib
open MeasureTheory Measure Set Filter Topology
open scoped ENNReal

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes2.Volume

private theorem diag : volume {p : ℝ × ℝ | p.2 = p.1} = 0 := by
  rw [volume_eq_prod, prod_apply (measurableSet_eq_fun measurable_snd measurable_fst)]
  simp [preimage, Set.setOf_eq_eq_singleton]

private theorem tri : volume {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} * 2 = 1 := by
  let S := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}
  have hm : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
  have hs : volume (Prod.swap ⁻¹' S) = volume S := by
    rw [volume_eq_prod, ← Measure.map_apply measurable_swap hm, prod_swap]
  have hd : AEDisjoint volume S (Prod.swap ⁻¹' S) := by
    exact measure_mono_null (fun p hp => le_antisymm hp.1.2.1 hp.2.2.1) diag
  have hu : S ∪ Prod.swap ⁻¹' S = Icc (0:ℝ) 1 ×ˢ Icc 0 1 := by
    ext ⟨x,y⟩
    simp [S, mem_Icc]
    grind
  change volume S * 2 = _
  rw [mul_two, ← hs, ← measure_union₀ hd (hm.preimage measurable_swap).nullMeasurableSet, hu,
    volume_eq_prod, prod_prod]
  norm_num [Real.volume_Icc]

theorem find_the_factor (μ : Measure (ℝ × ℝ)) [μ.IsAddLeftInvariant]
    (h : μ (Ico 0 2 ×ˢ Ico 0 3) = 12) :
    μ (Ico 0 1 ×ˢ Ico 0 1) = 2 ∧
    μ {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} = 1 ∧
    μ {p | p.2 = p.1} = 0 ∧
    9 * μ (Ico 0 (1/3) ×ˢ Ico 0 (1/3)) = 2 := by
  haveI : IsLocallyFiniteMeasure μ := by
    constructor
    intro p
    let a : ℝ × ℝ := (1,1) - p
    refine ⟨(fun x => a + x) ⁻¹' (Ico 0 2 ×ˢ Ico 0 3), ?_, ?_⟩
    · apply (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      change Ico 0 2 ×ˢ Ico 0 3 ∈ 𝓝 (a + p)
      simp only [a, sub_add_cancel]
      exact prod_mem_nhds (Ico_mem_nhds (by norm_num) (by norm_num))
        (Ico_mem_nhds (by norm_num) (by norm_num))
    · rw [measure_preimage_add, h]; norm_num
  have hs := isAddLeftInvariant_eq_smul μ volume
  conv_lhs at h => rw [hs, Measure.smul_apply, ENNReal.smul_def, volume_eq_prod, prod_prod]
  norm_num [Real.volume_Ico] at h
  rw [hs]
  simp only [Measure.smul_apply, ENNReal.smul_def]
  trace_state

#check generalized_tube_lemma
#check exists_rat_near
#check Rat.denseRange_cast
#check Measure.ext_of_isOpen
#check Measure.ext_of_isOpen_eq
#check Measure.map_count_apply
#check Measure.count_preimage
#check Measure.map_map
#check Measure.count_singleton

