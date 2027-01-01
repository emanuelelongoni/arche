import Arche.Lessons.Astra.AnaTilesCarleson1.Conv
import Arche.Lessons.Astra.AnaTilesCarleson1.Scale
import Arche.Lessons.Astra.AnaTilesCarleson1.Rings

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Dominance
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
open Arche.Lessons.Astra.AnaTilesCarleson1.Conv Arche.Lessons.Astra.AnaTilesCarleson1.Maximal


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}
variable {r : ℝ}

theorem shift_bound (h : 0 < r) (hr : r ≤ (2*J.len)⁻¹)
    (hx : x ∈ J.box) (hy : y ∈ J.box) (w : ℝ) :
    1+r*|w-y| ≤ 2*(1+r*|x-w|) := by
  have b := pos J
  have d : r*J.len ≤ 1 := by
    have := (le_inv_comm₀ h (by positivity)).mp hr
    rw [← one_div,le_div_iff₀ h] at this
    nlinarith
  have p := mul_le_mul_of_nonneg_left ((abs_sub_le w x y).trans
    (add_le_add le_rfl (close hx hy))) h.le
  rw [abs_sub_comm w x] at p
  linarith [mul_nonneg h.le (abs_nonneg (x-w))]

theorem kernel_bound (z : ℝ) (h : 0 < r) (hr : r ≤ (2*J.len)⁻¹)
    (hx : x ∈ J.box) (hy : y ∈ J.box) (g : Wave) (w : ℝ) :
    ‖g w * kernel z h (x-w)‖ ≤ 4 * constant k 2 * Rings.shell g y r w := by
  have d := const_nn k 2
  have b := rapid k 2 (r*(x-w))
  rw [abs_mul,abs_of_pos h] at b
  rw [norm_mul,ker_norm]
  have p : ‖k (r*(x-w))‖ ≤ constant k 2 * (1/(1+r*|x-w|)^2) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact b
  have a := Scale.compare (show 0 < 1+r*|x-w| by positivity)
    (show 0 < 1+r*|w-y| by positivity) (shift_bound h hr hx hy w)
  have f := p.trans (mul_le_mul_of_nonneg_left a d)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f h.le)
    (norm_nonneg _)).trans_eq ?_
  unfold Rings.shell;ring

def major := 40 * constant k 2
theorem major_nn : 0 ≤ major := mul_nonneg (by norm_num) (const_nn _ _)

theorem maximal (z : ℝ) (h : 0 < r) (hr : r ≤ (2*J.len)⁻¹)
    (hx : x ∈ J.box) (hy : y ∈ J.box) (g : Wave) :
    ‖conv z h g x‖ ≤ major * H g y := by
  rw [conv_eq]
  have c := mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (const_nn k 2)
  have i := (Rings.shell_int g y h).const_mul (4 * constant k 2)
  refine (norm_integral_le_of_norm_le i
    (Eventually.of_forall (kernel_bound z h hr hx hy g))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (Rings.maximal g y h) c).trans_eq (by unfold major;ring)
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Dominance

