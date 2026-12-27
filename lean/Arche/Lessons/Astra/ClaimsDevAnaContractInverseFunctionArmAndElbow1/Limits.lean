import Mathlib

open Real Filter Set
open scoped Topology
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow1.Limits

def bend (e : ℝ) := 2 * arccos (1 - e / 2)

private lemma angle {e : ℝ} (he : e ∈ Icc (0 : ℝ) 2) :
    bend e ∈ Icc 0 π ∧ 2 * cos (bend e / 2) = 2 - e ∧
    e = 4 * sin (bend e / 4) ^ 2 := by
  obtain ⟨h0, h2⟩ := he
  have h : 2 * cos (bend e / 2) = 2 - e := by
    unfold bend
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), cos_arccos (by linarith) (by linarith)]
    ring
  refine ⟨⟨mul_nonneg (by norm_num) (arccos_nonneg _), ?_⟩, h, ?_⟩
  · unfold bend
    linarith [arccos_le_pi_div_two.mpr (by linarith : 0 ≤ 1 - e / 2)]
  · rw [show bend e / 2 = 2 * (bend e / 4) by ring, cos_two_mul_eq_one_sub] at h
    linarith

theorem m6 :
    (∀ e ∈ Icc (0 : ℝ) 2, bend e ∈ Icc 0 π ∧ 2 * cos (bend e / 2) = 2 - e ∧
      (∀ b ∈ Icc 0 π, 2 * cos (b / 2) = 2 - e → b = bend e) ∧
      e = 4 * sin (bend e / 4) ^ 2) ∧
    Tendsto (fun e => bend e / (2 * √e)) (𝓝[>] 0) (𝓝 1) := by
  constructor
  · intro e he
    obtain ⟨h, hc, hs⟩ := angle he
    refine ⟨h, hc, ?_, hs⟩
    rintro b ⟨hb, hp⟩ eq
    unfold bend
    rw [show 1 - e / 2 = cos (b / 2) by linarith,
      arccos_cos (by linarith) (by linarith [pi_pos])]
    ring
  · have h : Continuous (fun e => sinc (bend e / 4)) := by
      unfold bend
      fun_prop
    have ht : Tendsto (fun e => sinc (bend e / 4)) (𝓝[>] 0) (𝓝 1) := by
      simpa [bend] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (h.tendsto 0)
    have hh := ht.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    rw [inv_one] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))] with e he h2
    change 0 < e at he
    change e < 2 at h2
    obtain ⟨hb, _, hs⟩ := angle (e := e) ⟨he.le, h2.le⟩
    have hp : 0 < bend e := mul_pos (by norm_num) (arccos_pos.mpr (by linarith))
    have hn := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ bend e / 4)
      (by linarith [hb.2, pi_pos])
    have root : √e = 2 * sin (bend e / 4) := by
      rw [Real.sqrt_eq_iff_eq_sq he.le (by positivity)]
      nlinarith
    change (sinc (bend e / 4))⁻¹ = _
    rw [sinc_of_ne_zero (by linarith), inv_div, root]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

def wave (x : ℝ) := x + 2 * x ^ 2 * sin x⁻¹

private lemma origin : HasDerivAt wave 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hz : Tendsto (fun t : ℝ => t * sin t⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun t : ℝ => |t|)
    · intro t
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({0} : Set ℝ)ᶜ) (continuous_abs.tendsto (0 : ℝ)))
  have ht : Tendsto (fun t => 1 + 2 * (t * sin t⁻¹)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using (hz.const_mul 2).const_add 1
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp only [wave, zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero,
    smul_eq_mul]
  field_simp

private lemma away {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt wave (1 + 4*x*sin x⁻¹ - 2*cos x⁻¹) x := by
  have h := hasDerivAt_id' x
  convert h.add (((h.pow 2).const_mul 2).mul (h.inv hx).sin) using 1
  · ext t; simp [wave, mul_comm]
  · simp only [Pi.inv_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    <;> ring

theorem m7 :
    wave 0 = 0 ∧ Differentiable ℝ wave ∧ deriv wave 0 = 1 ∧
    ∀ a b : ℝ, a < 0 → 0 < b → ¬ InjOn wave (Ioo a b) := by
  have hd : Differentiable ℝ wave := by
    intro x
    by_cases hx : x = 0
    · subst x; exact origin.differentiableAt
    exact (away hx).differentiableAt
  refine ⟨by simp [wave], hd, origin.deriv, ?_⟩
  intro a b ha hb hinj
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (ha.trans hb) hd.continuous.continuousOn hinj
    with h | h
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hb
    let t : ℝ := ((n + 1 : ℕ) : ℝ) * (2 * π)
    have hp : 0 < t := by unfold t; positivity
    have hl : (n : ℝ) + 1 ≤ t := by
      unfold t
      push_cast
      exact le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three])
    have hi : t⁻¹ ∈ Ioo a b := by
      refine ⟨ha.trans (inv_pos.mpr hp), ?_⟩
      rw [← one_div]
      exact (one_div_le_one_div_of_le (by positivity) hl).trans_lt hn
    have hneg : deriv wave t⁻¹ = -1 := by
      have hs : sin t = 0 := by simpa [t] using sin_nat_mul_two_pi_sub 0 (n+1)
      rw [(away (inv_ne_zero hp.ne')).deriv, inv_inv, hs, show cos t = 1 from
        cos_nat_mul_two_pi (n+1)]
      ring
    have hpos := h.monotoneOn.derivWithin_nonneg (x := t⁻¹)
    rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hi), hneg] at hpos
    norm_num at hpos
  · have hneg := h.antitoneOn.derivWithin_nonpos (x := 0)
    rw [derivWithin_of_mem_nhds (Ioo_mem_nhds ha hb), origin.deriv] at hneg
    norm_num at hneg

end Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow1.Limits
