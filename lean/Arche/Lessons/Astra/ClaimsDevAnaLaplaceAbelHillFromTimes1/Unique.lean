import Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Beta

open MeasureTheory Set Real Filter Topology

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Unique

-- The square can replace the triangle, since the reciprocal square root
-- vanishes on the nonpositive half-line under Lean's conventions.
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
    _ = π := Beta.certificate t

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

theorem certificate {H : ℝ} (hH : 0 < H) (φ : ℝ → ℝ) (hc : ContinuousOn φ (Icc 0 H))
    (zero : ∀ h ∈ Ioc 0 H, (∫ v in Icc 0 h, φ v / √(h-v)) = 0) :
    ∀ x ∈ Icc 0 H, φ x = 0 := by
  have prim (y : ℝ) (hy : y ∈ Ioo 0 H) : (∫ v in (0 : ℝ)..y, φ v) = 0 := by
    have hi : IntegrableOn φ (Ioo 0 y) :=
      (hc.integrableOn_Icc).mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hy.2.le))
    have e := twice φ hi
    have z : (∫ h in Ioo 0 y, (∫ v in Ioo 0 h, φ v / √(h-v)) / √(y-h)) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro h hh
      dsimp only
      rw [setIntegral_congr_set Ioo_ae_eq_Icc,zero h ⟨hh.1,(hh.2.trans hy.2).le⟩,zero_div]
    rw [intervalIntegral.integral_of_le hy.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact (mul_eq_zero.mp (e.symm.trans z)).resolve_right Real.pi_ne_zero
  have eq : EqOn φ (fun _ => 0) (Ioo 0 H) := by
    intro x hx
    have inc : Icc 0 x ⊆ Icc 0 H := Icc_subset_Icc_right hx.2.le
    have der := intervalIntegral.integral_hasDerivAt_right
      ((hc.mono inc).intervalIntegrable_of_Icc hx.1.le)
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))
    exact der.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => prim y hy))
  exact fun _ hx => eq.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hH.ne]) hx

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Unique
