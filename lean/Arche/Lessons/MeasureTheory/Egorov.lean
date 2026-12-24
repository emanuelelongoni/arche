import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Arche.Lessons.MeasureTheory.Egorov

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- ana.measure.egorov.proof -/
theorem egorov [IsFiniteMeasure μ] {f : ℕ → X → ℂ} {F : X → ℂ}
    (hf : ∀ n, Measurable (f n)) (hF : Measurable F)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ B, MeasurableSet B ∧ μ B < ENNReal.ofReal ε ∧ TendstoUniformlyOn f F atTop Bᶜ := by
  let r := fun k : ℕ => 1 / ((k : ℝ) + 1)
  let S := fun k N => ⋃ n ≥ N, {x | r k < dist (F x) (f n x)}
  have ms (k N) : MeasurableSet (S k N) :=
    .iUnion fun n => .iUnion fun _ => measurableSet_lt measurable_const (hF.dist (hf n))
  let a := ENNReal.ofReal (ε / 4)
  have pick (k : ℕ) : ∃ N, μ (S k N) < a * (2⁻¹)^k := by
    have dec : Antitone (S k) := by
      intro i j hij
      exact iUnion₂_subset fun n hn => fun _ hx => mem_iUnion₂.mpr ⟨n, hij.trans hn, hx⟩
    have null : μ (⋂ N, S k N) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [lim] with x hx
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (Metric.tendsto_nhds.mp hx (r k) (by unfold r; positivity))
      intro bad
      obtain ⟨n, hn, h⟩ := mem_iUnion₂.mp (mem_iInter.mp bad N)
      exact (not_lt_of_ge (le_of_lt (by rw [dist_comm]; exact hN n hn :
        dist (F x) (f n x) < r k))) h
    have t := tendsto_measure_iInter_atTop (μ := μ)
      (fun N => (ms k N).nullMeasurableSet) dec ⟨0, measure_ne_top _ _⟩
    rw [null] at t
    exact (t.eventually (gt_mem_nhds (show 0 < a * (2⁻¹)^k by
      exact pos_of_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4)).ne'
        (pow_ne_zero _ (by simp)))))).exists
  choose N hN using pick
  refine ⟨⋃ k, S k (N k), .iUnion fun k => ms k _, ?_, ?_⟩
  · apply lt_of_le_of_lt (measure_iUnion_le _)
    apply lt_of_le_of_lt (tsum_le_tsum (fun k => (hN k).le))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    unfold a
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_lt_ofReal_iff he |>.mpr (by linarith)
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro d hd
    obtain ⟨k, hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hd)).exists
    filter_upwards [eventually_ge_atTop (N k)] with n hn x hx
    apply lt_of_le_of_lt _ hk
    exact le_of_not_gt fun h => hx (mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨n, hn, h⟩⟩)

end Arche.Lessons.MeasureTheory.Egorov
