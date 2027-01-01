import Arche.Lessons.Astra.AnaTilesCarleson1.Cutoff
import Arche.Lessons.Astra.AnaTilesCarleson1.Packets
import Arche.Lessons.Astra.AnaTilesCarleson1.Norms

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Conv
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.Astra.AnaTilesCarleson1.Nested
open Arche.Lessons.Astra.AnaTilesCarleson1.Halves
open Arche.Lessons.Astra.AnaTilesCarleson1.Order Arche.Lessons.Astra.AnaTilesCarleson1.Fourier
open Arche.Lessons.Astra.AnaTilesCarleson1.Cutoff Arche.Lessons.Astra.AnaTilesCarleson1.Packets
open Arche.Lessons.Astra.AnaTilesCarleson1.Norms


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}
variable {r : ℝ}

def L := ∫ x, ‖k x‖
theorem Lnn : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)

theorem ker_norm (z : ℝ) (h : 0 < r) (x : ℝ) :
    ‖kernel z h x‖ = r * ‖k (r*x)‖ := by
  rw [kernel_eq,norm_mul,norm_mul,Norms.norm_cis,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h]

theorem mass_kernel (z : ℝ) (h : 0 < r) (x : ℝ) : (∫ y, ‖kernel z h (x-y)‖) = L := by
  rw [integral_sub_left_eq_self (fun y => ‖kernel z h y‖) volume]
  simp_rw [ker_norm]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => ‖k y‖),smul_eq_mul,
    abs_of_pos (inv_pos.mpr h),← mul_assoc,mul_inv_cancel₀ h.ne',one_mul];rfl

theorem uniform (z : ℝ) (h : 0 < r) (g : Wave) (x : ℝ) {b : ℝ} (p : ∀ y, ‖g y‖ ≤ b) :
    ‖conv z h g x‖ ≤ b * L := by
  rw [conv_eq]
  have i := (((show Integrable (kernel z h) from (kernel z h).integrable).norm).comp_sub_left x).const_mul b
  refine (norm_integral_le_of_norm_le i (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul];exact mul_le_mul_of_nonneg_right (p y) (norm_nonneg _)
  rw [integral_const_mul,mass_kernel]
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Conv

