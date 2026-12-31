import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoEightSignItOnlyFalls1.Exponential

open Real Filter Topology Set

noncomputable def numerator (x : ℝ) := exp x - 1 - x * exp x

lemma negative {x : ℝ} (hx : 0 < x) : numerator x < 0 := by
  have falls : StrictAntiOn numerator (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) (by unfold numerator; fun_prop) ?_
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have d : HasDerivAt numerator (exp t - (1 * exp t + t * exp t)) t :=
      ((hasDerivAt_exp t).sub_const 1).sub ((hasDerivAt_id' t).mul (hasDerivAt_exp t))
    rw [d.deriv, one_mul, sub_add_cancel_left]
    exact neg_neg_of_pos (mul_pos ht (exp_pos _))
  have h := falls (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  simpa [show numerator 0 = 0 by simp [numerator]] using h

/-- Claim m3. The limit holds on both sides of zero. -/
theorem certificate :
    StrictAntiOn (fun x : ℝ => x / (exp x - 1)) (Ioi 0) ∧
    Tendsto (fun x : ℝ => x / (exp x - 1)) (𝓝[≠] 0) (𝓝 1) ∧
    ∀ x : ℝ, 0 < x → x / (exp x - 1) < 1 := by
  have falls : StrictAntiOn (fun x : ℝ => x / (exp x - 1)) (Ioi 0) := by
    have d (x : ℝ) (hx : 0 < x) := (hasDerivAt_id' x).div
      ((hasDerivAt_exp x).sub_const 1) (sub_ne_zero.mpr (one_lt_exp_iff.mpr hx).ne')
    refine strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ioi, mem_Ioi] at ht
    refine lt_of_eq_of_lt (d t ht).deriv ?_
    rw [one_mul]
    exact div_neg_of_neg_of_pos (negative ht) (sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr ht)))
  have lim : Tendsto (fun x : ℝ => x / (exp x - 1)) (𝓝[≠] 0) (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => (exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
      simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using (hasDerivAt_exp 0).tendsto_slope_zero
    simpa using h.inv₀ one_ne_zero
  refine ⟨falls, lim, ?_⟩
  intro x hx
  obtain ⟨y, hy, hyx⟩ := exists_between hx
  refine (falls hy hx hyx).trans_le ?_
  apply ge_of_tendsto (lim.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [Ioo_mem_nhdsGT hy] with z hz using (falls hz.1 hy hz.2).le

end Arche.Lessons.Astra.ClaimsDevGeoEightSignItOnlyFalls1.Exponential
