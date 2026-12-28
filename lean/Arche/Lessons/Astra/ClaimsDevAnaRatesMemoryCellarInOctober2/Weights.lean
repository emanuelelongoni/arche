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

/-- Percentage of the state at time three contributed by an interval of outside input. -/
def weight (a l r : ℝ) := 100 * ∫ s in l..r, a * exp (-a*(3-s))

lemma endpoints (a l r : ℝ) :
    weight a l r = 100 * (exp (-a*(3-r)) - exp (-a*(3-l))) := by
  unfold weight
  congr 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => exp (-a*(3-s)))
  · intro s _
    convert (((hasDerivAt_id' s).const_sub 3).const_mul (-a)).exp using 1
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

theorem threeDays (a : ℝ) (ha : 0 < a) (hh : log 2 / a = 1) :
    100 * exp (-a*3) = 25/2 ∧ weight a 2 3 = 50 ∧ weight a 1 2 = 25 ∧
    weight a 0 1 = 25/2 ∧
    100 * exp (-a*3) + weight a 0 1 + weight a 1 2 + weight a 2 3 = 100 := by
  have h₁ : exp (-a) = 1/2 := by simpa using halve ha hh
  have h₂ : exp (-a*2) = 1/4 := by
    rw [show -a*2 = -a + -a by ring, exp_add, h₁]
    norm_num
  have h₃ : exp (-a*3) = 1/8 := by
    rw [show -a*3 = -a*2 + -a by ring, exp_add, h₁,h₂]
    norm_num
  simp only [endpoints, sub_self, mul_zero, exp_zero, sub_zero, h₃,
    show (3:ℝ)-2 = 1 by norm_num, show (3:ℝ)-1 = 2 by norm_num, mul_one, h₁,h₂]
  norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober2.Weights
