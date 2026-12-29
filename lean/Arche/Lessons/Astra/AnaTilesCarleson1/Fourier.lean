import Arche.Lessons.Astra.AnaTilesCarleson1.Grid

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Fourier
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}
variable {l : ℝ}

def divide (h : 0 < l) : ℝ ≃L[ℝ] ℝ where
  toFun x := x/l
  invFun x := x*l
  left_inv _ := div_mul_cancel₀ _ h.ne'
  right_inv _ := mul_div_cancel_right₀ _ h.ne'
  map_add' _ _ := add_div _ _ _
  map_smul' _ _ := by simp [mul_div_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def dilation (h : 0 < l) (f : Wave) : Wave :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (divide h) f
def shift (b : ℝ) (f : Wave) : Wave := SchwartzMap.compSubConstCLM ℂ b f
def modulate (b : ℝ) (f : Wave) : Wave := 𝓕⁻ (shift b (𝓕 f))

theorem dilate (h : 0 < l) (f : Wave) (x : ℝ) : dilation h f x = f (x/l) := rfl
theorem translate (b : ℝ) (f : Wave) (x : ℝ) : shift b f x = f (x-b) := rfl

theorem transform (f : Wave) (y : ℝ) :
    𝓕 f y = ∫ x, cis (-y) x * f x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
  simp only [cis,Circle.smul_def,smul_eq_mul,neg_mul,mul_comm y]

theorem f_dilate (h : 0 < l) (f : Wave) (y : ℝ) :
    𝓕 (dilation h f) y = (l:ℂ) * 𝓕 f (l*y) := by
  rw [transform,transform,← Complex.real_smul]
  have e := Measure.integral_comp_div (fun x => cis (-(l*y)) x * f x) l
  rw [abs_of_pos h] at e
  rw [← e]
  apply integral_congr_ae
  filter_upwards with x
  rw [dilate,cis,cis,show -(l*y)*(x/l) = -y*x by field_simp]

theorem cis_add (b x a : ℝ) : cis b (x+a) = cis b x * cis b a := by
  rw [cis,cis,cis,mul_add,AddChar.map_add_eq_mul];rfl

theorem f_shift (b : ℝ) (f : Wave) (y : ℝ) :
    𝓕 (shift b f) y = cis (-y) b * 𝓕 f y := by
  rw [transform,transform,← integral_const_mul,← integral_add_right_eq_self
    (fun x => cis (-y) x * shift b f x) b]
  apply integral_congr_ae
  filter_upwards with x
  rw [translate,add_sub_cancel_right,cis_add];ring

theorem f_modulate (b : ℝ) (f : Wave) (y : ℝ) :
    𝓕 (modulate b f) y = 𝓕 f (y-b) := by simp [modulate,translate]

theorem modulation (b : ℝ) (f : Wave) (x : ℝ) :
    modulate b f x = f x * cis b x := by
  have inv (g : Wave) : 𝓕⁻ g x = 𝓕 g (-x) := by rw [SchwartzMap.fourierInv_apply_eq];rfl
  rw [modulate,inv,f_shift,← inv,FourierTransform.fourierInv_fourier_eq,neg_neg,cis,cis,
    mul_comm x b,mul_comm]
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Fourier

