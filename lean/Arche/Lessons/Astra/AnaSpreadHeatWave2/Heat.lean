import Arche.Lessons.Astra.AnaSpreadHeatWave2.Diverge
import Mathlib

namespace Arche.Lessons.Astra.AnaSpreadHeatWave2.Heat
open MeasureTheory Filter Real
open scoped Topology
noncomputable section

def kernel (x t : ℝ) (f : ℝ → ℝ) (y : ℝ) := exp (-((x-y)^2)/(4*t)) * f y

lemma gauss (x : ℝ) {t T : ℝ} (ht : 0 < t) (hT : t < T) :
    (∫ y, kernel x t (fun s => exp (s^2/(4*T))) y) =
      exp (x^2/(4*(T-t))) * √(π / ((T-t)/(4*T*t))) := by
  have hp := sub_pos.mpr hT
  have h := ht.trans hT
  let b := (T-t)/(4*T*t)
  have e : kernel x t (fun s => exp (s^2/(4*T))) =
      fun y => exp (x^2/(4*(T-t))) * exp (-b * (y + -(x*T/(T-t)))^2) := by
    funext y
    unfold kernel b
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [e, integral_const_mul, integral_add_right_eq_self (fun y : ℝ => exp (-b*y^2)),
    integral_gaussian]

lemma finite (x : ℝ) {t T : ℝ} (ht : 0 < t) (hT : t < T) :
    Integrable (kernel x t (fun s => exp (s^2/(4*T)))) := by
  apply Integrable.of_integral_ne_zero
  rw [gauss x ht hT]
  have hp := sub_pos.mpr hT
  have h := ht.trans hT
  positivity

lemma general (x : ℝ) {t T C : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (ht : 0 < t) (hT : t < T) (hb : ∀ y, |f y| ≤ C * exp (y^2/(4*T))) :
    Integrable (kernel x t f) := by
  apply Integrable.mono' ((finite x ht hT).const_mul C)
    (show Continuous (kernel x t f) by unfold kernel; fun_prop).aestronglyMeasurable
  apply ae_of_all
  intro y
  simp only [kernel,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb y) (exp_pos _).le

lemma value (x : ℝ) {t : ℝ} (ht : 0 < t) (h : t < 1) :
    1 / √(4*π*t) * (∫ y, kernel x t (fun s => exp (s^2/4)) y) =
      1 / √(1-t) * exp (x^2/(4*(1-t))) := by
  have e := gauss x ht h
  simp only [mul_one] at e
  rw [e,show π / ((1-t)/(4*t)) = 4*π*t/(1-t) by field_simp,
    Real.sqrt_div (by positivity)]
  have hp := sub_pos.mpr h
  field_simp

def start (y : ℝ) := exp (y^2/4)
def temp (x t : ℝ) := 1 / √(4*π*t) * ∫ y, kernel x t start y

lemma blow : Tendsto (temp 0) (𝓝[<] 1) atTop := by
  have h : Tendsto (fun t : ℝ => √(1-t)) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (show Continuous (fun t : ℝ => √(1-t)) by fun_prop).continuousWithinAt
        (x := 1) (s := Set.Iio 1) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.mpr (sub_pos.mpr ht)
  apply (tendsto_inv_nhdsGT_zero.comp h).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  simpa [temp,show start = fun y => exp (y^2/4) from rfl] using! (value 0 (Set.mem_Ioi.mp ht') (Set.mem_Iio.mp ht)).symm

lemma bounded (x : ℝ) {t C : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (ht : 0 < t) (hb : ∀ y, |f y| ≤ C) : Integrable (kernel x t f) := by
  apply general x (C := C) hf ht (show t < t+1 by linarith)
  intro y
  exact (hb y).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (hb y))
    (Real.one_le_exp (by positivity)))

theorem certificate :
    Continuous start ∧
    (∀ x t : ℝ, 0 < t → t < 1 → Integrable (kernel x t start) ∧
      temp x t = 1 / √(1-t) * exp (x^2/(4*(1-t)))) ∧
    Tendsto (temp 0) (𝓝[<] 1) atTop ∧
    (∀ y, kernel 0 1 start y = 1) ∧
    (∀ x t : ℝ, 1 < t → Tendsto (kernel x t start) (comap (fun y : ℝ => |y|) atTop) atTop) ∧
    (∀ t : ℝ, 1 ≤ t → (∫⁻ y, ENNReal.ofReal (kernel 0 t start y)) = ⊤) ∧
    (∀ (f : ℝ → ℝ) (C x t : ℝ), Continuous f → 0 < t → (∀ y, |f y| ≤ C) →
      Integrable (kernel x t f)) ∧
    (∀ (f : ℝ → ℝ) (C x t T : ℝ), Continuous f → 0 < t → t < T →
      (∀ y, |f y| ≤ C * exp (y^2/(4*T))) → Integrable (kernel x t f)) := by
  obtain ⟨u,v,w⟩ := Diverge.divergence
  refine ⟨by unfold start; fun_prop,fun x t ht h => ⟨?_,value x ht h⟩,blow,u,v,w,
    fun _ _ x _ => bounded x,fun _ _ x _ _ => general x⟩
  simpa only [mul_one] using! finite x ht h

end
end Arche.Lessons.Astra.AnaSpreadHeatWave2.Heat
