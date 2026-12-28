import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock1.Spikes
open MeasureTheory Set Filter Topology
noncomputable section

def spike (n : ℕ) : ℝ → ℝ := (Ioo (0 : ℝ) (1/n)).indicator fun _ => (n : ℝ)

def moving (n : ℕ) : ℝ → ℝ := (Icc (n : ℝ) (n+1)).indicator fun _ => (1 : ℝ)

lemma spike_limit (x : ℝ) : Tendsto (fun n => spike n x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : 0 < x
  · filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hx)] with n hn
    exact (indicator_of_notMem (show x ∉ Ioo (0 : ℝ) (1/n) from fun h => hn.not_ge h.2.le) _).symm
  · exact Eventually.of_forall fun n =>
      (indicator_of_notMem (show x ∉ Ioo (0 : ℝ) (1/n) from fun h => hx h.1) _).symm

lemma spike_area (n : ℕ) (hn : 1 ≤ n) :
    (∫ x in Icc (0:ℝ) 1, spike n x) = 1 := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have bound : 1 / (n : ℝ) ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using
    (show (1:ℝ) ≤ n by exact_mod_cast hn))
  have sub : Ioo (0 : ℝ) (1/n) ⊆ Icc 0 1 :=
    fun _ hx => ⟨hx.1.le, hx.2.le.trans bound⟩
  rw [spike, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right sub,
    setIntegral_const, Real.volume_real_Ioo_of_le (by positivity), smul_eq_mul, sub_zero,
    div_mul_cancel₀ _ pos.ne']

lemma moving_limit (x : ℝ) : Tendsto (fun n => moving n x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x)] with n hn
  exact (indicator_of_notMem (show x ∉ Icc (n : ℝ) (n+1) from fun h => hn.not_ge h.1) _).symm

lemma moving_mass (n : ℕ) : (∫ x, |moving n x|) = 1 := by
  have nonneg (x : ℝ) : 0 ≤ moving n x := by
    unfold moving indicator
    split <;> norm_num
  simp_rw [fun x => abs_of_nonneg (nonneg x)]
  rw [moving,integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  ring

lemma moving_no_measure (g : ℝ → ℝ) : ¬ TendstoInMeasure volume moving atTop g := by
  intro h
  obtain ⟨s,hs,hg⟩ := h.exists_seq_tendsto_ae
  have eq : g =ᵐ[volume] (fun _ => (0:ℝ)) :=
    hg.mono fun x hx => tendsto_nhds_unique hx ((moving_limit x).comp hs.tendsto_atTop)
  have ht := tendstoInMeasure_iff_norm.mp (h.congr_right eq) 1 zero_lt_one
  have he (n : ℕ) : {x | 1 ≤ ‖moving n x - 0‖} = Icc (n : ℝ) (n+1) := by
    ext x
    by_cases hx : x ∈ Icc (n : ℝ) (n+1) <;> simp [moving,hx]
  simp_rw [he, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

theorem certificate :
    (∀ x, Tendsto (fun n => spike n x) atTop (𝓝 0)) ∧
    TendstoInMeasure (volume.restrict (Icc (0:ℝ) 1)) spike atTop (fun _ => 0) ∧
    (∀ n : ℕ, 1 ≤ n → (∫ x in Icc (0:ℝ) 1, spike n x) = 1) ∧
    (∀ x, Tendsto (fun n => moving n x) atTop (𝓝 0)) ∧
    (∀ n, (∫ x, |moving n x|) = 1) ∧
    (¬ Tendsto (fun n => ∫ x, |moving n x|) atTop (𝓝 0)) ∧
    (∀ g, ¬ TendstoInMeasure volume moving atTop g) := by
  refine ⟨spike_limit,?_,spike_area,moving_limit,moving_mass,?_,moving_no_measure⟩
  · exact tendstoInMeasure_of_tendsto_ae
      (fun n => (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable)
      (ae_of_all _ spike_limit)
  · intro ht
    simp_rw [moving_mass] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end
end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock1.Spikes
