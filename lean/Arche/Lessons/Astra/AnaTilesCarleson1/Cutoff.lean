import Arche.Lessons.Astra.AnaTilesCarleson1.Fourier

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Cutoff
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.Astra.AnaTilesCarleson1.Fourier


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}
variable {r : ℝ}

def bump : ContDiffBump (0:ℝ) := ⟨11/100,3/20,by norm_num,by norm_num⟩
def cutoff : Wave := (bump.hasCompactSupport.comp_left (g := Complex.ofReal)
    Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff)

def k : Wave := 𝓕⁻ cutoff

def kernel (z : ℝ) (h : 0 < r) : Wave :=
  (r:ℂ) • modulate z (dilation (inv_pos.mpr h) k)

def conv (z : ℝ) (h : 0 < r) (g : Wave) : Wave :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g (kernel z h)

theorem one (x : ℝ) (h : |x| ≤ 11/100) : cutoff x = 1 := by
  change (bump x : ℂ) = 1
  rw [bump.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff,Real.norm_eq_abs]),
    Complex.ofReal_one]

theorem zero (x : ℝ) (h : 3/20 ≤ |x|) : cutoff x = 0 := by
  change (bump x : ℂ) = 0
  rw [bump.zero_of_le_dist (by rwa [dist_zero_right,Real.norm_eq_abs]),Complex.ofReal_zero]

theorem kernel_eq (z : ℝ) (h : 0 < r) (x : ℝ) :
    kernel z h x = (r:ℂ) * (k (r*x) * cis z x) := by
  rw [kernel,smul_apply,modulation,dilate,smul_eq_mul,div_inv_eq_mul,mul_comm x r]

theorem f_kernel (z : ℝ) (h : 0 < r) (x : ℝ) :
    𝓕 (kernel z h) x = cutoff ((x-z)/r) := by
  rw [kernel,FourierTransform.fourier_smul,smul_apply,f_modulate,f_dilate,k,
    FourierTransform.fourier_fourierInv_eq,smul_eq_mul,← mul_assoc,Complex.ofReal_inv,
    mul_inv_cancel₀ (by exact_mod_cast h.ne'),one_mul,inv_mul_eq_div]

theorem conv_eq (z : ℝ) (h : 0 < r) (g : Wave) (x : ℝ) :
    conv z h g x = ∫ y, g y * kernel z h (x-y) := by
  rw [conv,SchwartzMap.convolution_apply];rfl

theorem f_conv (z : ℝ) (h : 0 < r) (g : Wave) (x : ℝ) :
    𝓕 (conv z h g) x = 𝓕 g x * cutoff ((x-z)/r) := by
  rw [conv,SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply]
  change 𝓕 g x * 𝓕 (kernel z h) x = _
  rw [f_kernel]

theorem conv_lin (z : ℝ) (h : 0 < r) (T : Finset Tile) (a : Tile → ℂ) (P : Tile → Wave) :
    conv z h (∑ s ∈ T, a s • P s) = ∑ s ∈ T, a s • conv z h (P s) := by
  unfold conv
  rw [map_sum]
  simp [map_smul]
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Cutoff

