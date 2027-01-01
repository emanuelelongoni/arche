import Arche.Lessons.Astra.AnaTilesCarleson1.Norms
import Arche.Lessons.Astra.AnaTilesCarleson1.Order
import Arche.Lessons.Astra.AnaTilesCarleson1.Decay

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Bounds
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
open Arche.Lessons.Astra.AnaTilesCarleson1.Order Arche.Lessons.Astra.AnaTilesCarleson1.Decay
open Arche.Lessons.Astra.AnaTilesCarleson1.Norms


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem envelope (φ : Wave) (I : D) (x : ℝ) :
    ‖φ ((x-I.mid)/I.len)‖ ≤ A φ / (slow I x)^20 := by
  rw [le_div_iff₀ (pow_pos (slow_pos I x) _),mul_comm]
  simpa only [abs_div,abs_of_pos (pos _)] using! rapid φ 20 ((x-I.mid)/I.len)

theorem weighted (φ : Wave) (h : Size T a σ) (p : s ∈ T) (x : ℝ) :
    ‖piece (packet φ) a s x‖ ≤ σ * A φ / (slow s.I x)^20 := by
  have b := Real.sqrt_pos.mpr (pos s.I)
  rw [piece,norm_mul,norm_packet]
  calc
    _ ≤ σ * Real.sqrt s.I.len * (_ * (A φ / slow s.I x ^ 20)) :=
      mul_le_mul (size_one h p) (mul_le_mul_of_nonneg_left (envelope φ s.I x) (by positivity))
        (by positivity) (mul_nonneg h.1 b.le)
    _ = _ := by field_simp

theorem point (φ : Wave) (h : Size T a σ) (p : s ∈ T) (x : ℝ) :
    ‖piece (packet φ) a s x‖ ≤ σ * A φ * bell s.I x := by
  refine (weighted φ h p x).trans ?_
  rw [bell,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (mul_nonneg h.1 (Ann _)) (pow_pos (slow_pos _ _) _)
    (pow_le_pow_right₀ (slow_ge _ _) (by decide))

theorem single (φ : Wave) (h : Size T a σ) (p : s ∈ T) (x : ℝ) :
    ‖piece (packet φ) a s x‖ ≤
      σ * A φ * s.I.len * (1/(slow s.I x)^10) * weight s.I x := by
  refine (weighted φ h p x).trans_eq ?_
  have b := pos s.I
  rw [weight,show 20=10+10 by rfl,pow_add];field_simp

theorem normalized (φ : Wave) (s : Tile) (x : ℝ) :
    ‖packet φ s x‖ ≤ (Real.sqrt s.I.len)⁻¹ * (A φ * bell s.I x) := by
  rw [norm_packet]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (envelope φ s.I x).trans ?_
  rw [bell,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (Ann _) (pow_pos (slow_pos _ _) _)
    (pow_le_pow_right₀ (slow_ge _ _) (by decide))
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Bounds

