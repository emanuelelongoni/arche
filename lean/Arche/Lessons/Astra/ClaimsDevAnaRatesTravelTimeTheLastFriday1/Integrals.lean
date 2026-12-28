import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Integrals
open MeasureTheory Set Real
open scoped ENNReal

lemma divergent (a : ℝ) (ha : -1 ≤ a) :
    (∫⁻ s : ℝ in Ici 1, ENNReal.ofReal (s ^ a)) = ∞ := by
  by_contra h
  have pos : 0 ≤ᵐ[volume.restrict (Ici (1:ℝ))] (fun s => s ^ a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact Real.rpow_nonneg (zero_le_one.trans (mem_Ici.mp hs)) _
  have hi := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) pos).mp h
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) ha
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp hi)

theorem last_days :
    IntegrableOn (fun s : ℝ => s ^ (-1.1 : ℝ)) (Ici 1) ∧
    (∫ s : ℝ in Ici 1, s ^ (-1.1 : ℝ)) = 10 ∧
    IntegrableOn (fun s : ℝ => 1/(1+s^2)) (Ici 1) ∧
    (∫⁻ s : ℝ in Ici 1, ENNReal.ofReal (s ^ (-1/2 : ℝ))) = ∞ ∧
    (∫⁻ s : ℝ in Ici 1, ENNReal.ofReal (s ^ (-1 : ℝ))) = ∞ := by
  refine ⟨?_,?_,?_,divergent _ (by norm_num),divergent _ le_rfl⟩
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  · rw [integral_Ici_eq_integral_Ioi,integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  · simpa only [one_div] using integrable_inv_one_add_sq.integrableOn (s := Ici 1)

end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Integrals

