import Arche.Lessons.LebesgueMeasure.Differentiation

open MeasureTheory Set Metric Filter Topology
open Arche.Lessons.LebesgueMeasure
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass1.Grain

theorem spike {a b : ℝ} {S : Set ℝ} (hs : MeasurableSet S) (lo : Ioo a b ⊆ S)
    (hi : S ⊆ Icc a b) (len : b - a = 1/1000000) :
    let h := S.indicator (fun _ => (1000 : ℝ))
    (∫ x, h x) = 1/1000 ∧
    ∀ c ∈ ({a,b} : Set ℝ), ∃ r > 0, 250 ≤ ⨍ y in ball c r, h y := by
  have m : volume.real S = 1/1000000 := by
    have e := le_antisymm (measure_mono hi (μ := volume)) (by
      rw [Real.volume_Icc, ← Real.volume_Ioo]
      exact measure_mono lo)
    rw [Measure.real,e,Real.volume_Icc,len,ENNReal.toReal_ofReal (by norm_num)]
  dsimp only
  constructor
  · rw [integral_indicator hs, setIntegral_const, smul_eq_mul, m]
    norm_num
  intro c hc
  refine ⟨2/1000000,by norm_num,?_⟩
  have sub : S ⊆ ball c (2/1000000) := by
    rw [Real.ball_eq_Ioo]
    intro x hx
    obtain ⟨l,u⟩ := hi hx
    simp at hc
    rcases hc with rfl | rfl <;> constructor <;> linarith
  rw [setAverage_eq, setIntegral_indicator hs, inter_eq_self_of_subset_right sub,
    setIntegral_const, smul_eq_mul, smul_eq_mul,m,Real.volume_real_ball (by norm_num)]
  norm_num

theorem dust {F : Set ℝ} (sub : F ⊆ Icc 0 1) {r : ℝ} (hr : 0 < r) :
    volume.real (F ∩ Ioo (-r) r) / volume.real (Ioo (-r) r) ≤ 1/2 := by
  have h : F ∩ Ioo (-r) r ⊆ Ico 0 r := fun _ hx => ⟨(sub hx.1).1,hx.2.2⟩
  have l := measureReal_mono h (μ := volume)
  rw [Real.volume_real_Ico_of_le hr.le,sub_zero] at l
  rw [Real.volume_real_Ioo_of_le (by linarith),div_le_iff₀ (by linarith)]
  linarith

theorem half : ¬ ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Icc 0 1 ∧
    ∀ I : Set ℝ, OrdConnected I → I ⊆ Icc 0 1 →
      volume.real (A ∩ I) = volume.real I / 2 := by
  rintro ⟨A,hA,_,h⟩
  have e : volume (Ioo (0:ℝ) 1) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [Differentiation.density volume hA] with x hx
    rintro ⟨l,u⟩
    have c : Tendsto (fun r : ℝ => volume.real (A ∩ ball x r) / volume.real (ball x r))
        (𝓝[>] 0) (𝓝 (1/2)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (lt_min l (sub_pos.mpr u)))] with r hr he
      change 0 < r at hr
      obtain ⟨i,j⟩ := lt_min_iff.mp he
      have sub : ball x r ⊆ Icc (0:ℝ) 1 := by
        rw [Real.ball_eq_Ioo]
        exact Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith))
      rw [h _ (by rw [Real.ball_eq_Ioo]; infer_instance) sub, Real.volume_real_ball hr.le]
      field_simp
    have eq := tendsto_nhds_unique hx c
    by_cases ha : x ∈ A <;> simp [ha] at eq
  norm_num [Real.volume_Ioo] at e

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass1.Grain
