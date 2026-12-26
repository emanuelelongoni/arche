import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.AnaIntegrateAnalysis1.InMeasure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : ℕ → X → ℂ} {f : X → ℂ}

def Converges (μ : Measure X) (F : ℕ → X → ℂ) (f : X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {x | ε < ‖F n x - f x‖}) atTop (𝓝 0)

/-- Markov applied to the p-th power of the error. -/
lemma from_mean (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p)
    (h : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖F n x - f x‖ ^ p) ∂μ) atTop (𝓝 0)) :
    Converges μ F f := by
  intro ε he
  let c := ENNReal.ofReal (ε ^ p)
  have hc : c ≠ 0 := by unfold c; positivity
  have t := ENNReal.Tendsto.const_mul (a := c⁻¹) h (Or.inr (ENNReal.inv_ne_top.mpr hc))
  rw [mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le) fun n => ?_
  rw [mul_comm, ← div_eq_mul_inv]
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div (by fun_prop) hc ENNReal.ofReal_ne_top)
  exact fun x hx => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow he.le
    (le_of_lt (show ε < ‖F n x - f x‖ from hx)) (by linarith))

/-- Select summable bad sets and use Borel-Cantelli. -/
lemma subsequence (h : Converges μ F f) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ x ∂μ, Tendsto (fun i => F (u i) x) atTop (𝓝 (f x)) := by
  have m : TendstoInMeasure μ F atTop f := by
    refine tendstoInMeasure_iff_norm.mpr fun ε he =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h _ (half_pos he))
        (fun _ => zero_le) fun n => measure_mono fun x hx => lt_of_lt_of_le (half_lt_self he) hx
  let u := ExistsSeqTendstoAe.seqTendstoAeSeq m
  let S := fun k => {x | (2 : ℝ≥0∞)⁻¹ ^ k ≤ edist (F (u k) x) (f x)}
  have bound : ∀ k, μ (S k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k :=
    fun k => ExistsSeqTendstoAe.seqTendstoAeSeq_spec m k (u k) le_rfl
  have fin : (∑' k, μ (S k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum bound)
    simp [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  refine ⟨u, ExistsSeqTendstoAe.seqTendstoAeSeq_strictMono m, ?_⟩
  filter_upwards [ae_eventually_notMem fin] with x hx
  refine EMetric.tendsto_nhds.mpr fun ε he => ?_
  have t := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp)
  filter_upwards [hx, t.eventually (gt_mem_nhds he)] with k hk hke
  exact lt_trans (lt_of_not_ge hk) hke

/-- Decreasing unions of bad tails have null intersection. -/
lemma from_points [IsFiniteMeasure μ] (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Converges μ F f := by
  intro ε he
  let S := fun N : ℕ => ⋃ n ≥ N, {x | ε < ‖F n x - f x‖}
  have ms (N) : MeasurableSet (S N) := MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const ((hF n).sub hf).norm
  have anti : Antitone S := fun _ _ hab => iUnion₂_subset fun n hn =>
    subset_iUnion₂_of_subset n (hab.trans hn) Subset.rfl
  have z : μ (⋂ N, S N) = 0 := by
    apply measure_mono_null (t := {x | ¬ Tendsto (fun n => F n x) atTop (𝓝 (f x))}) _ (ae_iff.mp h)
    intro x hx' hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx ε he)
    obtain ⟨n,hn,hn'⟩ := mem_iUnion₂.mp (mem_iInter.mp hx' N)
    have a := hN n hn
    rw [dist_eq_norm_sub] at a
    exact (not_lt_of_ge a.le) hn'
  have t := tendsto_measure_iInter_atTop (μ := μ) (fun n => (ms n).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [z] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le)
    fun n => measure_mono (subset_iUnion₂_of_subset n le_rfl Subset.rfl)

theorem in_measure (hF : ∀ n, Measurable (F n)) (hf : Measurable f) :
    (∀ p : ℝ, 1 ≤ p →
      Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖F n x - f x‖ ^ p) ∂μ) atTop (𝓝 0) →
      Converges μ F f) ∧
    (Converges μ F f →
      ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ x ∂μ, Tendsto (fun i => F (u i) x) atTop (𝓝 (f x))) ∧
    (IsFiniteMeasure μ → (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
      Converges μ F f) :=
  ⟨fun _ hp => from_mean hF hf hp, subsequence, fun _ => from_points hF hf⟩

end Arche.Lessons.Astra.AnaIntegrateAnalysis1.InMeasure
