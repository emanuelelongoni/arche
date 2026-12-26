import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.AnaStepsComputation2.Trap

open Bornology

noncomputable def R (z : ℂ) := (1+z/2)/(1-z/2)

lemma ratio (z : ℂ) : R z = (2+z)/(2-z) := by
  unfold R
  rw [← mul_div_mul_left _ _ (two_ne_zero : (2:ℂ) ≠ 0)]
  congr 1 <;> ring

lemma compare (z : ℂ) (hz : z ≠ 2) :
    (‖R z‖ < 1 ↔ z.re < 0) ∧ (‖R z‖ = 1 ↔ z.re = 0) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  rw [ratio,norm_div,div_lt_one hp,div_eq_one_iff_eq hp.ne']
  have diff : ‖2+z‖^2 - ‖2-z‖^2 = 8*z.re := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  have h := norm_nonneg (2+z)
  constructor <;> constructor <;> intro H <;> nlinarith

theorem certificate :
    (∀ (h : ℝ) (l z x : ℂ), 0 < h → h*l ≠ 2 →
      (x = z + h/2*(l*z+l*x) ↔ x = R (h*l)*z)) ∧
    (∀ z : ℂ, z ≠ 2 → (‖R z‖ < 1 ↔ z.re < 0) ∧ (‖R z‖ = 1 ↔ z.re = 0)) ∧
    (∀ (h : ℝ) (l : ℂ), 0 < h → h*l ≠ 2 →
      (Tendsto (fun k : ℕ => R (h*l)^k) atTop (𝓝 0) ↔
       Tendsto (fun t : ℝ => Complex.exp (l*t)) atTop (𝓝 0))) ∧
    Tendsto R (cobounded ℂ) (𝓝 (-1)) ∧
    (∀ z u x : ℂ, z ≠ 1 → (x = u+z*x ↔ x = 1/(1-z)*u)) ∧
    Tendsto (fun z : ℂ => 1/(1-z)) (cobounded ℂ) (𝓝 0) := by
  refine ⟨?_,compare,?_,?_,?_,?_⟩
  · intro h l z x _ hn
    rw [ratio,div_mul_eq_mul_div (2+↑h*l) _ z,eq_div_iff (sub_ne_zero.mpr hn.symm)]
    constructor
    · intro H; linear_combination 2*H
    · intro H; linear_combination H/2
  · intro h l hh hn
    rw [tendsto_pow_atTop_nhds_zero_iff_norm_lt_one,(compare _ hn).1,
      Complex.tendsto_exp_nhds_zero_iff]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
      sub_zero,]
    rw [show h*l.re < 0 ↔ l.re < 0 by simpa using (mul_lt_mul_iff_right₀ hh : h*l.re < h*0 ↔ l.re < 0)]
    exact (tendsto_const_mul_atBot_iff_neg (r := l.re) (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).symm
  · have H : Tendsto (fun z : ℂ => -1+4*(2-z)⁻¹) (cobounded ℂ) (𝓝 (-1)) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x := (-1:ℂ))).add
        ((tendsto_inv₀_cobounded.comp (tendsto_const_sub_cobounded (2:ℂ))).const_mul 4)
    apply H.congr'
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 2)] with z hz
    have ne : (2:ℂ)-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hz)
    rw [ratio]
    field_simp
    ring
  · intro z u x hn
    rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr hn.symm)]
    constructor <;> intro H <;> linear_combination H
  · simpa [Function.comp_def,one_div] using
      tendsto_inv₀_cobounded.comp (tendsto_const_sub_cobounded (1:ℂ))

end Arche.Lessons.Astra.AnaStepsComputation2.Trap
