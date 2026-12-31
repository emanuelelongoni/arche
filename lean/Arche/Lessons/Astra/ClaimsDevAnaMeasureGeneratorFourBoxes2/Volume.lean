import Mathlib
open MeasureTheory Measure Set Filter Topology
open scoped ENNReal

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes2.Volume

private theorem diag : volume {p : ℝ × ℝ | p.2 = p.1} = 0 := by
  rw [volume_eq_prod, prod_apply (measurableSet_eq_fun measurable_snd measurable_fst)]
  simp [preimage]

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
  rw [mul_two, ← congrArg (volume S + ·) hs, ← measure_union₀' hm.nullMeasurableSet hd, hu,
    volume_eq_prod, prod_prod]
  norm_num [Real.volume_Icc]

theorem find_the_factor (μ : Measure (ℝ × ℝ)) [μ.IsAddLeftInvariant]
    (h : μ (Ico 0 2 ×ˢ Ico 0 3) = 12) :
    μ (Ico 0 1 ×ˢ Ico 0 1) = 2 ∧
    μ {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} = 1 ∧
    μ {p | p.2 = p.1} = 0 ∧
    9 * μ (Ico 0 (1/3) ×ˢ Ico 0 (1/3)) = 2 := by
  have : IsLocallyFiniteMeasure μ := by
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
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0∞, μ = c • volume :=
    ⟨↑(μ.addHaarScalarFactor volume), isAddLeftInvariant_eq_smul μ volume⟩
  rw [hc, smul_apply, smul_eq_mul, volume_eq_prod, prod_prod] at h
  norm_num [Real.volume_Ico] at h
  have hc' : c = 2 := by
    apply (ENNReal.mul_left_inj (c := 6) (by norm_num) (by norm_num)).mp
    rw [h]; norm_num
  rw [hc, hc']
  simp only [smul_apply, smul_eq_mul, diag, mul_zero]
  refine ⟨?_, (mul_comm _ _).trans tri, trivial, ?_⟩
  · rw [volume_eq_prod, prod_prod]
    norm_num [Real.volume_Ico]
  · rw [volume_eq_prod, prod_prod, Real.volume_Ico, sub_zero]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num

def Fixed (μ : Measure ℝ) (a : ℝ) :=
  ∀ s : Set ℝ, μ ((fun x => a + x) ⁻¹' s) = μ s

theorem fixed_iff (μ : Measure ℝ) (a : ℝ) :
    Fixed μ a ↔ ∀ s : Set ℝ, MeasurableSet s → μ ((fun x => a + x) ⁻¹' s) = μ s := by
  refine ⟨fun h s _ => h s, fun h s => ?_⟩
  let e := MeasurableEquiv.addLeft a
  have he : μ.map e = μ := by
    ext t ht
    rw [e.map_apply]
    exact h t ht
  change μ (e ⁻¹' s) = μ s
  rw [← e.map_apply, he]

private theorem rational (μ : Measure ℝ) (h : ∀ q : ℚ, Fixed μ q)
    (hu : μ (Ico 0 1) = 5) : μ = (5 : ℝ≥0∞) • volume := by
  have : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show -x < 1-x by linarith)
    refine ⟨(fun t => (q:ℝ) + t) ⁻¹' Ico 0 1, ?_, ?_⟩
    · apply (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      exact Ico_mem_nhds (show 0 < (q:ℝ) + x by linarith) (by change (q:ℝ) + x < 1; linarith)
    · rw [h q _, hu]; norm_num
  have le (a : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
      μ ((fun x => a + x) ⁻¹' s) ≤ μ s := by
    rw [(hs.preimage (show Measurable (fun x : ℝ => a + x) by fun_prop)).measure_eq_iSup_isCompact μ,
      s.measure_eq_iInf_isOpen μ]
    refine iSup_le fun K => iSup_le fun hk => iSup_le fun hK =>
      le_iInf fun U => le_iInf fun hu' => le_iInf fun hU => ?_
    obtain ⟨V,W,hV,_,ha,hW,hVW⟩ := generalized_tube_lemma
      (isCompact_singleton (x := a)) hK (hU.preimage (continuous_fst.add continuous_snd))
      (by rintro ⟨b,x⟩ ⟨hb,hx⟩; obtain rfl : b = a := hb; exact hu' (hk hx))
    obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open hV ⟨a,ha rfl⟩
    rw [← h q U]
    exact measure_mono fun x hx => hVW (show ((q:ℝ),x) ∈ V ×ˢ W from ⟨hq,hW hx⟩)
  have : μ.IsAddLeftInvariant := by
    constructor
    intro a
    ext s hs
    rw [Measure.map_apply (show Measurable (fun x : ℝ => a + x) by fun_prop) hs]
    refine le_antisymm (le a s hs) ?_
    simpa [preimage_preimage, Function.comp_def] using le (-a)
      ((fun x => a + x) ⁻¹' s) (hs.preimage (show Measurable (fun x : ℝ => a + x) by fun_prop))
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0∞, μ = c • volume :=
    ⟨↑(μ.addHaarScalarFactor volume), isAddLeftInvariant_eq_smul μ volume⟩
  rw [hc, smul_apply, smul_eq_mul] at hu
  norm_num [Real.volume_Ico] at hu
  rw [hc, hu]

theorem which_must_be_length :
    (∀ μ : Measure ℝ, (∀ x : ℝ, Fixed μ x) → μ (Ico 0 1) = 5 → μ = (5 : ℝ≥0∞) • volume) ∧
    (∃ μ : Measure ℝ, (∀ n : ℤ, Fixed μ n) ∧ μ (Ico 0 1) = 5 ∧ μ ≠ (5 : ℝ≥0∞) • volume) ∧
    (∀ μ : Measure ℝ, (∀ q : ℚ, Fixed μ q) → μ (Ico 0 1) = 5 → μ = (5 : ℝ≥0∞) • volume) ∧
    (∃ μ : Measure ℝ, (∀ x : ℝ, Fixed μ x) ∧ ∀ c : ℝ≥0∞, μ ≠ c • volume) := by
  refine ⟨fun μ h => rational μ (fun _ => h _), ?_, rational, count,
    fun x s => measure_preimage_add count x s, ?_⟩
  · let f := fun k : ℤ => (k : ℝ)
    have hf : Measurable f := measurable_of_countable f
    refine ⟨(5 : ℝ≥0∞) • Measure.map f count, ?_, ?_, ?_⟩
    · intro n
      apply (fixed_iff _ _).mpr
      intro s hs
      have hm : Measurable (fun x : ℝ => (n:ℝ) + x) := by fun_prop
      rw [smul_apply, smul_apply, Measure.map_apply hf (hs.preimage hm), Measure.map_apply hf hs,
        ← measure_preimage_add count n (f ⁻¹' s)]
      simp [preimage_preimage, f]
    · have he : f ⁻¹' Ico 0 1 = {0} := by
        ext k
        simp [f, mem_Ico]
        omega
      rw [smul_apply, Measure.map_apply hf measurableSet_Ico, he, count_singleton, smul_eq_mul,
        mul_one]
    · intro e
      have he : f ⁻¹' {0} = {0} := by ext k; simp [f]
      have h := congrArg (fun μ : Measure ℝ => μ {0}) e
      simp only [smul_apply, smul_eq_mul, Measure.map_apply hf (measurableSet_singleton 0),
        he, count_singleton, measure_singleton] at h
      norm_num at h
  · intro c e
    have h := congrArg (fun μ : Measure ℝ => μ {0}) e
    simp [smul_apply] at h

end Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes2.Volume
