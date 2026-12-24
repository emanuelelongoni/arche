import Mathlib
import Arche.Lessons.LebesgueMeasure.Vitali

open Set Metric MeasureTheory Measure Filter Topology
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.LebesgueMeasure.Maximal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure E)

def maximal (x : E) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, ν (ball x r) / μ (ball x r)

variable {t : ℝ≥0∞}

omit [BorelSpace E] in
lemma big_iff (x : E) : t < maximal μ ν x ↔
    ∃ r : ℝ, 0 < r ∧ t * μ (ball x r) < ν (ball x r) := by
  simp only [maximal, lt_iSup_iff, exists_prop]
  exact exists_congr fun r => and_congr_right fun hr =>
    ENNReal.lt_div_iff_mul_lt (.inl (measure_ball_pos μ x hr).ne')
      (.inl measure_ball_lt_top.ne)

lemma level_open (ht : t ≠ ∞) : IsOpen {x | t < maximal μ ν x} := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨r, hr, h⟩ := (big_iff μ ν x).mp hx
  let v := fun s : ℝ => t * (ENNReal.ofReal (s ^ Module.finrank ℝ E) * μ (ball 0 1))
  have cv : Continuous v :=
    (ENNReal.continuous_const_mul ht).comp
      ((ENNReal.continuous_mul_const measure_ball_lt_top.ne).comp
        (ENNReal.continuous_ofReal.comp (continuous_id.pow _)))
  rw [μ.addHaar_ball_of_pos x hr] at h
  have he : ∀ᶠ s in 𝓝[>] r, v s < ν (ball x r) :=
    (cv.continuousWithinAt : ContinuousWithinAt v (Ioi r) r).eventually
      (gt_mem_nhds h)
  obtain ⟨s, hv, hs⟩ := (he.and self_mem_nhdsWithin).exists
  change r < s at hs
  refine ⟨s - r, sub_pos.mpr hs, fun y hy => (big_iff μ ν y).mpr ⟨s, hr.trans hs, ?_⟩⟩
  rw [μ.addHaar_ball_of_pos y (hr.trans hs)]
  apply hv.trans_le
  apply measure_mono
  apply ball_subset_ball'
  rw [mem_ball, dist_comm] at hy
  linarith

def factor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ E)

lemma compact_bound (ht : t ≠ 0) (ht' : t ≠ ∞)
    {K : Set E} (hk : IsCompact K) (hK : K ⊆ {x | t < maximal μ ν x}) :
    μ K ≤ factor E * (ν univ / t) := by
  have pick (x : K) := (big_iff μ ν x.val).mp (hK x.property)
  choose r hr hm using pick
  let B := fun x : K => ball x.val (r x)
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover B (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr _)⟩)
  obtain ⟨u, _, hd, hu⟩ := Vitali.triples (fun x : K => x.val) r s
  calc
    μ K ≤ μ (⋃ i ∈ u, ball i.val (3 * r i)) := measure_mono (hs.trans hu)
    _ ≤ ∑ i ∈ u, μ (ball i.val (3 * r i)) := measure_biUnion_finset_le _ _
    _ = factor E * ∑ i ∈ u, μ (B i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp [B, factor]
        rw [μ.addHaar_ball_mul_of_pos i.val (by norm_num : (0:ℝ) < 3),
          μ.addHaar_ball_center i.val]
    _ ≤ factor E * (ν univ / t) := by
      apply mul_le_mul_right
      rw [ENNReal.le_div_iff_mul_le (.inl ht) (.inl ht'), Finset.sum_mul]
      calc
        _ ≤ ∑ i ∈ u, ν (B i) := Finset.sum_le_sum fun i _ => by
          rw [mul_comm]; exact (hm i).le
        _ = ν (⋃ i ∈ u, B i) := (measure_biUnion_finset hd (fun _ _ => measurableSet_ball)).symm
        _ ≤ ν univ := measure_mono (subset_univ _)

lemma weak (ht : t ≠ 0) (ht' : t ≠ ∞) :
    μ {x | t < maximal μ ν x} ≤ factor E * (ν univ / t) := by
  let U := {x | t < maximal μ ν x}
  have ho : IsOpen U := level_open μ ν ht'
  let := ho.locallyCompactSpace
  let C := fun n => Subtype.val '' compactCovering U n
  have mono : Monotone C := fun _ _ h => image_mono (compactCovering_subset U h)
  have cover : (⋃ n, C n) = U := by
    simp [C, ← image_iUnion, iUnion_compactCovering]
  change μ U ≤ _
  rw [← cover, mono.measure_iUnion]
  exact iSup_le fun n => compact_bound μ ν ht ht'
    ((isCompact_compactCovering U n).image continuous_subtypeVal)
    (by rintro _ ⟨x, _, rfl⟩; exact x.property)

/-- ana.lebesgue.maximal.proof. The mass measure integrates the norm of f. -/
theorem maximal_inequality {f : E → ℂ} (_hf : Integrable f μ)
    (ht : 0 < t) (ht' : t ≠ ∞) :
    let M := fun x => ⨆ r : ℝ, ⨆ _ : 0 < r, (∫⁻ y in ball x r, ‖f y‖ₑ ∂μ) / μ (ball x r)
    IsOpen {x | t < M x} ∧ μ {x | t < M x} ≤ factor E * ((∫⁻ y, ‖f y‖ₑ ∂μ) / t) := by
  let mass := μ.withDensity fun x => ‖f x‖ₑ
  simpa only [mass, maximal, withDensity_apply _ measurableSet_ball, withDensity_apply _ .univ,
    restrict_univ] using And.intro (level_open μ mass ht') (weak μ mass ht.ne' ht')

end Arche.Lessons.LebesgueMeasure.Maximal
