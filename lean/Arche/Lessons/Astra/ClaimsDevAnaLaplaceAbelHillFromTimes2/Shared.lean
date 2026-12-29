import Mathlib
open Real Set MeasureTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Shared
theorem kernel {h : ℝ} (hp : 0 < h) :
    (∫ y in Ioo 0 h, 1 / Real.sqrt (h-y)) = 2 * Real.sqrt h := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_comp_sub_left (fun x => 1 / Real.sqrt x), sub_self, sub_zero]
  have eq : (fun x : ℝ => 1 / Real.sqrt x) = fun x => x ^ (-(1/2:ℝ)) := by
    funext x
    rw [one_div,Real.rpow_neg_eq_inv_rpow,← Real.sqrt_eq_rpow,Real.sqrt_inv]
  rw [eq,integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2))),
    show -(1/2:ℝ)+1 = 1/2 by norm_num, Real.zero_rpow (by norm_num),← Real.sqrt_eq_rpow]
  ring
open intervalIntegral in
theorem beta {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo 0 t, 1 / √(s*(t-s))) = π := by
  let f := fun θ : ℝ => t * sin θ ^ 2
  let d := fun θ : ℝ => 2*t*sin θ*cos θ
  let g := fun s : ℝ => 1 / √(s*(t-s))
  have hp := Real.pi_div_two_pos
  have hd (θ : ℝ) (_ : θ ∈ Ioo (min 0 (π/2)) (max 0 (π/2))) :
      HasDerivAt f (d θ) θ := by
    convert! ((hasDerivAt_sin θ).pow 2).const_mul t using 1
    norm_num [d]
    ring
  have pos (θ : ℝ) (h : θ ∈ Ioo 0 (π/2)) : 0 < sin θ ∧ 0 < cos θ :=
    ⟨sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2]), cos_pos_of_mem_Ioo ⟨by linarith [h.1],h.2⟩⟩
  have hpos (θ : ℝ) (h : θ ∈ Ioo (min 0 (π/2)) (max 0 (π/2))) : 0 ≤ d θ := by
    rw [min_eq_left hp.le,max_eq_right hp.le] at h
    obtain ⟨hs,hc⟩ := pos θ h
    unfold d
    positivity
  have sub := integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    (show ContinuousOn f _ from by unfold f; fun_prop) hd hpos
  rw [show f 0 = 0 by simp [f], show f (π/2) = t by simp [f],
    integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,integral_of_le hp.le,
    integral_Ioc_eq_integral_Ioo] at sub
  change (∫ s in Ioo 0 t, g s) = π
  rw [← sub]
  calc
    _ = ∫ _ in Ioo (0:ℝ) (π/2), (2:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ h
      obtain ⟨hs,hc⟩ := pos θ h
      have e : f θ * (t-f θ) = (t*sin θ*cos θ)^2 := by
        unfold f
        rw [mul_pow (t*sin θ), cos_sq']
        ring
      simp only [Function.comp_apply,g,e,sqrt_sq (by positivity : 0 ≤ t*sin θ*cos θ),d]
      field_simp
    _ = π := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le hp.le,intervalIntegral.integral_const]
      simp

def k (y v h : ℝ) : ℝ := 1 / √(h-v) / √(y-h)

lemma inner {y v : ℝ} (hv : v ∈ Ioo 0 y) :
    (∫ h in Ioo 0 y, k y v h) = π := by
  have t := sub_pos.mpr hv.2
  let w (s : ℝ) := 1 / √(s * (y-v-s))
  calc
    _ = ∫ h in Ioo v y, k y v h := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_left hv.1.le) ?_
      rintro h ⟨hh,out⟩
      have le : h ≤ v := le_of_not_gt (fun lt => out ⟨lt,hh.2⟩)
      simp [k,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr le)]
    _ = ∫ h in Ioo v y, w (h-v) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro h hh
      dsimp only [k, w]
      rw [show y-v-(h-v) = y-h by ring,Real.sqrt_mul (sub_nonneg.mpr hh.1.le)]
      simp [div_eq_mul_inv,mul_comm]
    _ = ∫ s in Ioo 0 (y-v), w s := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hv.2.le,
        intervalIntegral.integral_comp_sub_right w, sub_self,
        intervalIntegral.integral_of_le t.le, setIntegral_congr_set Ioo_ae_eq_Ioc]
    _ = π := beta t

lemma twice {y : ℝ} (φ : ℝ → ℝ) (hi : IntegrableOn φ (Ioo 0 y)) :
    (∫ h in Ioo 0 y, (∫ v in Ioo 0 h, φ v / √(h-v)) / √(y-h)) =
      (∫ v in Ioo 0 y, φ v) * π := by
  let μ := volume.restrict (Ioo 0 y)
  let F (v h : ℝ) := φ v * k y v h
  have meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    hi.aestronglyMeasurable.comp_fst.mul
      (show Measurable (fun z : ℝ × ℝ => k y z.1 z.2) by unfold k; fun_prop).aestronglyMeasurable
  have absint : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine (integrable_prod_iff meas).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := y))] with v hv
      have int : Integrable (k y v) μ := Integrable.of_integral_ne_zero
        ((inner hv).trans_ne Real.pi_ne_zero)
      exact int.const_mul (φ v)
    · refine (hi.norm.mul_const π).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := y))] with v hv
      have nonneg (h : ℝ) : 0 ≤ k y v h := by unfold k; positivity
      change ‖φ v‖ * π = ∫ h in Ioo 0 y, ‖φ v * k y v h‖
      simp_rw [norm_mul,show ∀ h, ‖k y v h‖ = k y v h from
          fun h => Real.norm_of_nonneg (nonneg h), integral_const_mul, inner hv]
  calc
    _ = ∫ h in Ioo 0 y, ∫ v in Ioo 0 y, F v h := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro h hh
      have eq : (∫ v in Ioo 0 y, φ v / √(h-v)) = ∫ v in Ioo 0 h, φ v / √(h-v) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
          (Ioo_subset_Ioo_right hh.2.le) ?_
        rintro v ⟨hv,out⟩
        have le : h ≤ v := le_of_not_gt (fun lt => out ⟨hv.1,lt⟩)
        simp [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr le)]
      dsimp only
      rw [← eq, ← integral_div]
      apply integral_congr_ae
      filter_upwards with v
      simp only [F,k,div_eq_mul_inv,one_mul,mul_assoc]
    _ = ∫ v in Ioo 0 y, ∫ h in Ioo 0 y, F v h := (integral_integral_swap absint).symm
    _ = _ := by
      rw [← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      dsimp only [F]
      rw [integral_const_mul,inner hv]

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Shared
