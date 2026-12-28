import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne3.Velocity

open Set Filter Topology Real

/-- The ratio (v-W)/(v+W) has a linear evolution even when the initial
velocity is above terminal speed. -/
lemma speed {W L : ℝ} (hw : 0 < W) (hl : 0 < L) (v : ℝ → ℝ)
    (hv : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt v ((W^2 - v t ^ 2)/L) (Ici 0) t)
    (h0 : 0 ≤ v 0) :
    (∀ t ∈ Ici (0:ℝ), 0 ≤ v t ∧ (v t < W ↔ v 0 < W) ∧ (W < v t ↔ W < v 0)) ∧
    Tendsto v atTop (𝓝 W) := by
  have nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ v t := by
    have hc : ContinuousOn v (Icc 0 t) :=
      fun x hx => (hv x hx.1).continuousWithinAt.mono Icc_subset_Ici_self
    have fence := image_le_of_deriv_right_lt_deriv_boundary
      (f := fun x => -v x) (f' := fun x => -((W^2 - v x ^ 2)/L))
      (B := fun _ => 0) (B' := fun _ => 0)
      hc.neg (fun x hx => (hv x hx.1).neg.mono (Ici_subset_Ici.mpr hx.1))
      (neg_nonpos.mpr h0) (fun x => hasDerivAt_const x (0 : ℝ)) (by
        intro x _ he
        simp only [neg_eq_zero] at he
        simp only [he, sq, zero_mul, sub_zero, neg_lt_zero]
        positivity)
    exact neg_nonpos.mp (fence ⟨ht, le_rfl⟩)
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 < v t + W := add_pos_of_nonneg_of_pos (nn t ht) hw
  let a := 2 * W / L
  let r := fun t => (v t - W) / (v t + W)
  let F := fun t => r t * exp (a * t)
  have hd (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : HasDerivWithinAt F 0 (Ici 0) t := by
    have h := hv t ht
    have hp := pos t ht
    convert ((h.sub_const W).div (h.add_const W) hp.ne').mul
      (((hasDerivAt_id' t).const_mul a).exp.hasDerivWithinAt) using 1
    dsimp [a]
    field_simp
    ring
  have eq (t : ℝ) (ht : 0 ≤ t) : r t * exp (a * t) = r 0 := by
    have hF : F t = F 0 := by
      apply (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
        (𝕜 := ℝ) (fun x hx => (hd x hx).differentiableWithinAt) _ ht (mem_Ici.mpr le_rfl)
      intro x hx
      rw [← norm_eq_zero, ← norm_derivWithin_eq_norm_fderivWithin,
        (hd x hx).derivWithin (uniqueDiffOn_Ici _ x hx), norm_zero]
    simpa [F] using hF
  constructor
  · intro t ht
    have hn : r t < 0 ↔ r 0 < 0 := by
      rw [← eq t ht]
      have hmul : r t * exp (a * t) < 0 * exp (a * t) ↔ r t < 0 := mul_lt_mul_iff_left₀ (exp_pos _)
      simpa only [zero_mul] using hmul.symm
    have hp : 0 < r t ↔ 0 < r 0 := by rw [← eq t ht, mul_pos_iff_of_pos_right (exp_pos _)]
    refine ⟨nn t ht, ?_, ?_⟩
    · simpa only [r, div_lt_iff₀ (pos t ht), div_lt_iff₀ (pos 0 le_rfl),
        zero_mul, sub_neg] using hn
    · simpa only [r, div_pos_iff_of_pos_right (pos t ht), div_pos_iff_of_pos_right (pos 0 le_rfl),
        sub_pos] using hp
  · have ha : 0 < a := by unfold a; positivity
    have hr : Tendsto r atTop (𝓝 0) := by
      have ht := tendsto_const_nhds (x := r 0) |>.div_atTop
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha))
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (eq_div_iff (exp_pos _).ne').mpr (eq t ht) |>.symm
    have hlim := ((hr.const_add 1).const_mul W).div (hr.const_sub 1) (by norm_num)
    simp only [add_zero, mul_one, sub_zero, div_one] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hp := pos t ht
    have hne : 1 - r t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((div_lt_one hp).mpr (by linarith)))
    apply (div_eq_iff hne).mpr
    unfold r
    field_simp
    ring

end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne3.Velocity
