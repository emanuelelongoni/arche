import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Arche.Lessons.MeasureTheory.Monotone

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- ana.measure.monotone.proof. The simple functions in the supremum have finite values. -/
theorem convergence (μ : Measure X) {f : ℕ → X → ℝ≥0∞} {F : X → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (inc : Monotone f)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, F x ∂μ)) := by
  let I := fun n => ∫⁻ x, f n x ∂μ
  have increasing : Monotone I := fun _ _ h => lintegral_mono (inc h)
  have upper : iSup I ≤ ∫⁻ x, F x ∂μ := by
    refine iSup_le fun n => lintegral_mono fun x => ?_
    exact ge_of_tendsto (lim x) (eventually_atTop.2 ⟨n, fun m h => inc h x⟩)
  have lower : (∫⁻ x, F x ∂μ) ≤ iSup I := by
    rw [lintegral_eq_nnreal]
    refine iSup_le fun s => iSup_le fun hs =>
      ENNReal.le_of_forall_lt_one_mul_le fun c hc => ?_
    let t := s.map ENNReal.ofNNReal
    let u := SimpleFunc.const X c * t
    let E := fun n => {x | u x ≤ f n x}
    have meas (n) : MeasurableSet (E n) := measurableSet_le u.measurable (hf n)
    have mono : Monotone E := fun _ _ h x hx => le_trans hx (inc h x)
    have cover : (⋃ n, E n) = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      by_cases hz : s x = 0
      · exact ⟨0, show c * (s x : ℝ≥0∞) ≤ f 0 x by simp [hz]⟩
      have strict : c * (s x : ℝ≥0∞) < F x := by
        apply lt_of_lt_of_le _ (hs x)
        obtain ⟨r, rfl, _⟩ := ENNReal.lt_iff_exists_coe.mp hc
        rw [← ENNReal.coe_mul, ENNReal.coe_lt_coe]
        exact mul_lt_of_lt_one_left (pos_of_ne_zero hz) (ENNReal.coe_lt_coe.mp hc)
      obtain ⟨n, hn⟩ := ((lim x).eventually (lt_mem_nhds strict)).exists
      exact ⟨n, hn.le⟩
    have bound (n) : (u.restrict (E n)).lintegral μ ≤ I n := by
      rw [← SimpleFunc.lintegral_eq_lintegral]
      refine lintegral_mono fun x => ?_
      rw [SimpleFunc.restrict_apply _ (meas n)]
      exact indicator_apply_le fun h => h
    have exhaust (y : ℝ≥0∞) :
        μ (u ⁻¹' {y}) = ⨆ n, μ (u ⁻¹' {y} ∩ E n) := by
      have m : Monotone (fun n => u ⁻¹' {y} ∩ E n) :=
        fun _ _ h => inter_subset_inter_right _ (mono h)
      rw [← m.measure_iUnion, ← inter_iUnion, cover, inter_univ]
    calc
      c * t.lintegral μ = u.lintegral μ := (SimpleFunc.const_mul_lintegral t c).symm
      _ = ∑ y ∈ u.range, ⨆ n, y * μ (u ⁻¹' {y} ∩ E n) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [exhaust, ENNReal.mul_iSup]
      _ = ⨆ n, (u.restrict (E n)).lintegral μ := by
        rw [ENNReal.finsetSum_iSup_of_monotone]
        · exact iSup_congr fun n => (SimpleFunc.restrict_lintegral u (meas n)).symm
        · exact fun y _ _ h => mul_le_mul_right (measure_mono
            (inter_subset_inter_right _ (mono h))) _
      _ ≤ iSup I := iSup_mono bound
  rw [← le_antisymm upper lower]
  exact tendsto_atTop_iSup increasing

end Arche.Lessons.MeasureTheory.Monotone
