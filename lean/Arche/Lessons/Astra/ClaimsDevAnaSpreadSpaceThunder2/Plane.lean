import Mathlib

open InnerProductSpace Metric Set Real MeasureTheory

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Plane

abbrev E := EuclideanSpace ℝ (Fin 2)

private theorem kernel (R : ℝ) :
    IntegrableOn (fun y : E => (√(R ^ 2 - ‖y‖ ^ 2))⁻¹) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun r => (√(R ^ 2 - r ^ 2))⁻¹)]
  simp only [E, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, pow_one, smul_eq_mul]
  refine (intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun r => -√(R ^ 2 - r ^ 2)) (by fun_prop) ?_ ?_).mono_set Ioo_subset_Ioc_self
  · intro r hr
    have h : 0 < R ^ 2 - r ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hr.2 hr.1.le (by decide))
    convert (((hasDerivAt_const r (R ^ 2)).sub ((hasDerivAt_id' r).pow 2)).sqrt h.ne').neg using 1
    simp only [Pi.sub_apply, Pi.pow_apply]
    ring
  · intro r hr
    exact mul_nonneg hr.1.le (inv_nonneg.mpr (sqrt_nonneg _))

noncomputable def sound (g : E → ℝ) (c : ℝ) (x : E) (t : ℝ) :=
  1 / (2 * π * c) * ∫ y in ball (0 : E) (c*t), g (x+y) / √(c^2*t^2 - ‖y‖^2)

theorem integrable (g : E → ℝ) (hg : Continuous g) (x : E) (c t : ℝ) :
    IntegrableOn (fun y => g (x+y) / √(c^2*t^2 - ‖y‖^2)) (ball 0 (c*t)) := by
  have h : Continuous (fun y => g (x+y)) := by fun_prop
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E) (c*t)).exists_bound_of_continuousOn h.continuousOn
  simp only [← mul_pow, div_eq_mul_inv]
  exact Integrable.bdd_mul (kernel (c*t)) h.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_ball).mono fun y hy => hM y (ball_subset_closedBall hy))

theorem sound_pos {g : E → ℝ} (hg : Continuous g) (hn : ∀ y, 0 ≤ g y)
    {c : ℝ} (hc : 0 < c) (x : E) (t : ℝ)
    (arrived : ∃ y : E, ‖y‖ < c*t ∧ 0 < g (x+y)) : 0 < sound g c x t := by
  let F := fun y : E => g (x+y) / √(c^2*t^2 - ‖y‖^2)
  have hp (y : E) (hy : y ∈ ball (0 : E) (c*t)) : 0 < √(c^2*t^2 - ‖y‖^2) := by
    rw [mem_ball,dist_zero_right] at hy
    rw [← mul_pow]
    exact sqrt_pos_of_pos (sub_pos.mpr (pow_lt_pow_left₀ hy (norm_nonneg _) (by decide)))
  have hf : ContinuousOn F (ball 0 (c*t)) :=
    (show ContinuousOn (fun y => g (x+y)) _ by fun_prop).div
      (show ContinuousOn (fun y : E => √(c^2*t^2 - ‖y‖^2)) _ by fun_prop) fun y hy => (hp y hy).ne'
  have hnn : 0 ≤ F := fun y => div_nonneg (hn _) (sqrt_nonneg _)
  apply mul_pos (by positivity : 0 < 1 / (2 * π * c))
  refine lt_of_le_of_ne (integral_nonneg hnn) ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg hnn (integrable g hg x c t)).mp hz.symm
  have he' := Measure.eqOn_of_ae_eq he hf continuousOn_const
    (by rw [isOpen_ball.interior_eq]; exact subset_closure)
  obtain ⟨y,hy,hgy⟩ := arrived
  have hmem : y ∈ ball (0 : E) (c*t) := by simpa [mem_ball] using hy
  exact (div_pos hgy (hp y hmem)).ne' (he' hmem)

theorem never_silent {g : E → ℝ} (hg : Continuous g) (hn : ∀ y, 0 ≤ g y)
    {c : ℝ} (hc : 0 < c) (x : E) {s t : ℝ} (ht : s ≤ t)
    (arrived : sound g c x s ≠ 0) : 0 < sound g c x t := by
  apply sound_pos hg hn hc
  by_contra! h
  apply arrived
  unfold sound
  rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro y hy
  rw [mem_ball,dist_zero_right] at hy
  rw [le_antisymm (h y (hy.trans_le (mul_le_mul_of_nonneg_left ht hc.le))) (hn _),zero_div]

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Plane
