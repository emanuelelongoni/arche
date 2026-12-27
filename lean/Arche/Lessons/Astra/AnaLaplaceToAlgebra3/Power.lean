import Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Shared

open MeasureTheory Set Filter Real
open scoped Topology
open Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Shared

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Power

noncomputable section

def K (a : ℝ) (t : ℝ) : ℂ := ↑(t^(a-1) / Real.Gamma a)

theorem moderate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Moderate b (K a) := by
  have hc : ContinuousOn (fun t : ℝ => t ^ (a-1)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun _ ht => Or.inl (mem_Ioi.mp ht).ne')
  refine ⟨hb.le, ?_, ?_, ?_⟩
  · exact Complex.continuous_ofReal.comp_continuousOn (hc.div_const _)
  · have hi : IntegrableOn (fun t : ℝ => t ^ (a-1)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (hi.div_const _).ofReal
  · obtain ⟨R,hR⟩ := eventually_atTop.1 ((isLittleO_rpow_exp_pos_mul_atTop (a-1) hb).def
      (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.mono (show Icc 1 R ⊆ Ioi (0 : ℝ) from fun _ h => zero_lt_one.trans_le h.1))
    have hg := Real.Gamma_pos_of_pos ha
    refine ⟨max 1 M / Real.Gamma a, by positivity, ?_⟩
    intro t ht
    unfold K
    rw [Complex.norm_real, norm_div, Real.norm_of_nonneg hg.le, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hg.le
    rcases le_total t R with h|h
    · refine (hM _ ⟨ht,h⟩).trans ((le_max_right 1 M).trans ?_)
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
        (mul_nonneg hb.le (zero_le_one.trans ht)))
    · have ht' := hR t h
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at ht'
      exact ht'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end

end Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Power
