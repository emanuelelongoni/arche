import Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Shared

open Real Set MeasureTheory
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Cause

def A (f : ℝ → ℝ) (h : ℝ) := ∫ y in Ioo 0 h, f y / √(h-y)

private lemma flip {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) :
    (∫ y in Ioo 0 h, f (h-y)) = ∫ y in Ioo 0 h, f y := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hh.le, ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_comp_sub_left, sub_self,sub_zero]

private lemma response (c : ℝ) {h : ℝ} (hh : 0 < h) :
    A (fun y => c * √y) h = c * (h * π / 2) := by
  let w := fun y : ℝ => 1 / √(y*(h-y))
  have beta : (∫ y in Ioo 0 h, w y) = π := Shared.beta hh
  have hw : IntegrableOn w (Ioo 0 h) :=
    by
      by_contra bad
      exact pi_ne_zero (beta.symm.trans (integral_undef bad))
  have i : IntegrableOn (fun y => y*w y) (Ioo 0 h) :=
    hw.bdd_mul (c := h) (by fun_prop) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
      rw [Real.norm_eq_abs,abs_of_pos hy.1]
      exact hy.2.le)
  have eq := flip hh (fun y => y*w y)
  have symm : (fun y => (h-y)*w (h-y)) = fun y => h*w y - y*w y := by
    funext y
    simp only [w,sub_sub_cancel,mul_comm (h-y) y,sub_mul]
  rw [symm,integral_sub (hw.const_mul h) i,integral_const_mul,beta] at eq
  have e : (∫ y in Ioo 0 h, y*w y) = h * π / 2 := by linarith
  rw [← e,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have p := hy.1
  have q : 0 < h-y := sub_pos.mpr hy.2
  dsimp only [w]
  rw [sqrt_mul p.le]
  field_simp
  rw [sq_sqrt p.le]

private lemma power {y : ℝ} (hy : 0 < y) :
    (∫ h in Ioo 0 y, √h) = 2/3 * (y*√y) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le]
  have eq : (fun x : ℝ => √x) = fun x => x ^ (1/2:ℝ) := by funext x; rw [sqrt_eq_rpow]
  rw [eq, integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2)),zero_rpow (by norm_num),
    rpow_add hy, rpow_one, ← sqrt_eq_rpow]
  ring

private lemma inverse {y : ℝ} (hy : 0 < y) : A id y = 4/3 * (y*√y) := by
  have k := Shared.kernel hy
  have i : IntegrableOn (fun h => 1 / √(y-h)) (Ioo 0 y) :=
    by
      by_contra bad
      exact (by positivity : 2*√y ≠ 0) (k.symm.trans (integral_undef bad))
  have j : IntegrableOn (fun h => √(y-h)) (Ioo 0 y) :=
    (show Continuous (fun h => √(y-h)) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have e : A id y = ∫ h in Ioo 0 y, y*(1/√(y-h))-√(y-h) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro h hh
    have p : 0 < y-h := sub_pos.mpr hh.2
    dsimp only [id]
    field_simp
    nlinarith [sq_sqrt p.le]
  rw [e,integral_sub (i.const_mul y) j,integral_const_mul,k,flip hy Real.sqrt,power hy]
  ring

theorem certificate :
    (¬ ∀ h : ℝ, 0 < h → A Real.sqrt h = h) ∧
    (∀ h : ℝ, 0 < h → A (fun y => 2/π*√y) h = h) ∧
    (¬ ∀ h : ℝ, 0 < h → A (fun y => π/2*√y) h = h) ∧
    (¬ ∀ h : ℝ, 0 < h → A (fun _ => 1) h = h) ∧
    ∀ y : ℝ, 0 < y →
      (∫ h in Ioo 0 y, 2/π*√h) = 1/π * A id y ∧ A id y = 4/3 * (y*√y) ∧
      HasDerivAt (fun z => 1/π * A id z) (2/π * √y) y := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    have e := response 1 zero_lt_one
    simp only [one_mul] at e
    change A Real.sqrt 1 = π/2 at e
    linarith [h 1 zero_lt_one,pi_gt_three]
  · intro h hh
    rw [response _ hh]
    field_simp
  · intro h
    have e := h 1 zero_lt_one
    rw [response _ zero_lt_one] at e
    nlinarith [pi_gt_three]
  · intro h
    have e := h 1 zero_lt_one
    unfold A at e
    rw [Shared.kernel zero_lt_one,sqrt_one] at e
    norm_num at e
  · intro y hy
    refine ⟨?_,inverse hy,?_⟩
    · rw [integral_const_mul,power hy,inverse hy]
      ring
    · have d := ((((hasDerivAt_id' y).mul (hasDerivAt_sqrt hy.ne')).const_mul (4/3)).const_mul (1/π))
      have e : 1/π * (4/3 * (1*√y+y*(1/(2*√y)))) = 2/π * √y := by
        field_simp
        nlinarith [sq_sqrt hy.le]
      rw [e] at d
      apply d.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hy] with z hz
      simp [inverse hz]

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Cause
