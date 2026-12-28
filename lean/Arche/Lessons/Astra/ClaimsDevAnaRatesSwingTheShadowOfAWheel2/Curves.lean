import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Curves

open Filter Topology

def Data (V : ℝ → ℝ) (a w : ℝ) : Prop :=
  ((∀ᶠ x in 𝓝 a, HasDerivAt V (deriv V x) x) ∧ deriv V a = 0 ∧
    HasDerivAt (deriv V) (w^2) a) ∧ (∀ᶠ x in 𝓝[≠] a, V a < V x) ∧ ContDiffAt ℝ 2 V a

private theorem certify {V : ℝ → ℝ} {a w : ℝ} (g : ℝ → ℝ)
    (h : ∀ᶠ x in 𝓝 a, HasDerivAt V (g x) x)
    (hg : g a = 0) (hd : HasDerivAt g (w^2) a)
    (hm : ∀ᶠ x in 𝓝[≠] a, V a < V x) (hc : ContDiffAt ℝ 2 V a) : Data V a w := by
  have he : deriv V =ᶠ[𝓝 a] g := h.mono fun _ hx => hx.deriv
  exact ⟨⟨h.mono (fun _ hx => hx.differentiableAt.hasDerivAt),
    he.eq_of_nhds.trans hg, hd.congr_of_eventuallyEq he⟩,hm,hc⟩

private lemma punctured (a : ℝ) : ∀ᶠ x in 𝓝[≠] a, x ≠ a := self_mem_nhdsWithin

theorem small1 : Data (fun x => 2*x^2 + x^3) 0 2 := by
  apply certify (fun x => 4*x + 3*x^2)
  · apply Eventually.of_forall
    intro x
    convert (((hasDerivAt_id' x).pow 2).const_mul 2).add ((hasDerivAt_id' x).pow 3) using 1
    ring
  · norm_num
  · convert ((hasDerivAt_id' (0 : ℝ)).const_mul 4).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul 3) using 1
    norm_num
  · filter_upwards [punctured 0, (lt_mem_nhds (show (-2 : ℝ) < 0 by norm_num) :
        ∀ᶠ x in 𝓝 (0 : ℝ), -2 < x).filter_mono nhdsWithin_le_nhds] with x h k
    nlinarith [mul_pos (sq_pos_of_ne_zero h) (show 0 < 2+x by linarith)]
  · fun_prop (disch := norm_num)

theorem small2 : Data (fun x => 2*x^4 - 4*x^2) 1 4 := by
  apply certify (fun x => 8*x^3 - 8*x)
  · apply Eventually.of_forall
    intro x
    convert (((hasDerivAt_id' x).pow 4).const_mul 2).sub
      (((hasDerivAt_id' x).pow 2).const_mul 4) using 1
    ring
  · norm_num
  · convert (((hasDerivAt_id' (1 : ℝ)).pow 3).const_mul 8).sub
      ((hasDerivAt_id' (1 : ℝ)).const_mul 8) using 1
    norm_num
  · filter_upwards [punctured 1, eventually_ne_nhdsWithin (show (1 : ℝ) ≠ -1 by norm_num)]
      with x h k
    have hz : x^2 - 1 ≠ 0 := by
      rw [show x^2 - 1 = (x-1)*(x+1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr h) (by exact fun he => k (by linarith))
    nlinarith [sq_pos_of_ne_zero hz]
  · fun_prop (disch := norm_num)

theorem small3 : Data (fun x => 9*(x - Real.log x)) 1 3 := by
  apply certify (fun x => 9*(1 - x⁻¹))
  · filter_upwards [eventually_ne_nhds one_ne_zero] with x h
    exact ((hasDerivAt_id' x).sub (Real.hasDerivAt_log h)).const_mul 9
  · norm_num
  · convert ((hasDerivAt_inv (show (1 : ℝ) ≠ 0 by norm_num)).const_sub 1).const_mul 9 using 1
    norm_num
  · filter_upwards [punctured 1, (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num) :
        ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x).filter_mono nhdsWithin_le_nhds] with x h k
    rw [Real.log_one]
    linarith [Real.log_lt_sub_one_of_pos k h]
  · fun_prop (disch := norm_num)

theorem keep1 : Data (fun x => 3*x^2) 0 (Real.sqrt 6) := by
  apply certify (fun x => 6*x)
  · apply Eventually.of_forall
    intro x
    convert ((hasDerivAt_id' x).pow 2).const_mul 3 using 1
    ring
  · norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 6
  · filter_upwards [punctured 0] with x h
    nlinarith [sq_pos_of_ne_zero h]
  · fun_prop (disch := norm_num)

theorem keep2 : Data (fun x => x^4) 0 0 := by
  apply certify (fun x => 4*x^3)
  · apply Eventually.of_forall
    intro x
    convert (hasDerivAt_id' x).pow 4 using 1
    ring
  · norm_num
  · convert ((hasDerivAt_id' (0 : ℝ)).pow 3).const_mul 4 using 1
    norm_num
  · filter_upwards [punctured 0] with x h
    nlinarith [sq_pos_of_ne_zero (pow_ne_zero 2 h)]
  · fun_prop (disch := norm_num)

theorem keep3 : Data (fun x => 1 - Real.cos x) 0 1 := by
  apply certify Real.sin
  · apply Eventually.of_forall
    intro x
    simpa using (Real.hasDerivAt_cos x).const_sub 1
  · exact Real.sin_zero
  · simpa using Real.hasDerivAt_sin 0
  · have bound : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < Real.pi :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
    filter_upwards [punctured 0, bound.filter_mono nhdsWithin_le_nhds] with x h k
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) k.le (abs_pos.mpr h)
    rw [Real.cos_abs] at hc
    linarith
  · fun_prop (disch := norm_num)

theorem keep4 : Data (fun x => x^2 + x^4) 0 (Real.sqrt 2) := by
  apply certify (fun x => 2*x + 4*x^3)
  · apply Eventually.of_forall
    intro x
    convert ((hasDerivAt_id' x).pow 2).add ((hasDerivAt_id' x).pow 4) using 1
    ring
  · norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul 2).add
      (((hasDerivAt_id' (0 : ℝ)).pow 3).const_mul 4) using 1
    norm_num
  · filter_upwards [punctured 0] with x h
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x^2)]
  · fun_prop (disch := norm_num)

theorem keep5 : Data (fun x => x^6) 0 0 := by
  apply certify (fun x => 6*x^5)
  · apply Eventually.of_forall
    intro x
    convert (hasDerivAt_id' x).pow 6 using 1
    ring
  · norm_num
  · convert ((hasDerivAt_id' (0 : ℝ)).pow 5).const_mul 6 using 1
    norm_num
  · filter_upwards [punctured 0] with x h
    nlinarith [sq_pos_of_ne_zero (pow_ne_zero 3 h)]
  · fun_prop (disch := norm_num)

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Curves
