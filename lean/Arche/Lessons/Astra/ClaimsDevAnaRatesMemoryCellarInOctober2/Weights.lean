import Arche.Lessons.Astra.AnaRates1.Memory

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober2.Weights
noncomputable section

open Real Set Arche.Lessons.Astra.AnaRates1.Memory

lemma halve {a h : ℝ} (ha : 0 < a) (hh : log 2 / a = h) :
    exp (-(h*a)) = 1/2 := by
  rw [← hh, div_mul_cancel₀ _ ha.ne', exp_neg, exp_log (by norm_num : (0:ℝ) < 2), one_div]

theorem gap {a : ℝ} (ha : 0 < a) (hh : log 2 / a = 2) (x : ℝ → ℝ) (hx : x 0 = 18)
    (dx : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt x (a*(2-x t)) (Ici 0) t) :
    x 2 = 10 ∧ x 4 = 6 ∧ x 6 = 4 ∧ ∀ t ≥ 0, 2 < x t := by
  have sol : Sol (Ici 0) (fun _ => a) (fun _ => a*2) x := by
    intro t ht
    simpa [mul_sub] using dx t ht
  have steady : Sol (Ici 0) (fun _ => a) (fun _ => a*2) (fun _ => 2) := by
    intro t _
    rw [sub_self]
    exact (hasDerivAt_const t (2:ℝ)).hasDerivWithinAt
  obtain ⟨K,h⟩ := difference (convex_Ici 0) (show (0:ℝ) ∈ Ici 0 by simp) continuousOn_const sol steady
  have k := h 0 (show (0:ℝ) ∈ Ici 0 by simp)
  have hk : K = 16 := by
    simp [A,hx] at k
    linarith
  have e (t : ℝ) (ht : 0 ≤ t) : x t - 2 = 16 * exp (-(t*a)) := by
    simpa [A, hk, smul_eq_mul] using h t ht
  have e₄ : exp (-(4*a)) = 1/4 := by
    rw [show -(4*a) = -(2*a) + -(2*a) by ring, exp_add, halve ha hh]
    norm_num
  have e₆ : exp (-(6*a)) = 1/8 := by
    rw [show -(6*a) = -(4*a) + -(2*a) by ring, exp_add, e₄, halve ha hh]
    norm_num
  refine ⟨?_,?_,?_,fun t ht => ?_⟩
  · linarith [e 2 (by norm_num), halve ha hh]
  · linarith [e 4 (by norm_num)]
  · linarith [e 6 (by norm_num)]
  · linarith [e t ht, exp_pos (-(t*a))]

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober2.Weights
