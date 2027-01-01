import Arche.Lessons.Astra.AnaTilesCarleson1.Packets
import Arche.Lessons.Astra.AnaTilesCarleson1.Cutoff

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Pass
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}
variable {r : ℝ}

theorem fourier_ext {f g : Wave} (h : ∀ x, 𝓕 f x = 𝓕 g x) : f = g := by
  have a : 𝓕 f = 𝓕 g := by ext x;exact h x
  simpa using congrArg (fun q : Wave => 𝓕⁻ q) a

theorem pass (ok : Allowed φ) (p : High t s) (h : 0 < r) (b : s.ω.len ≤ r/8) :
    conv t.ω.second.mid h (wave φ s) = wave φ s := by
  apply fourier_ext
  intro x
  rw [f_conv]
  by_cases z : 𝓕 (wave φ s) x = 0
  · rw [z,zero_mul]
  have d := offset ok p z
  rw [one,mul_one]
  rw [abs_div,abs_of_pos h,abs_sub_comm,abs_of_nonneg (by linarith [pos s.ω,d.1]),
    div_le_iff₀ h]
  linarith [d.2]

theorem stop (ok : Allowed φ) (p : High t s) (h : 0 < r) (b : r ≤ s.ω.len) :
    conv t.ω.second.mid h (wave φ s) = 0 := by
  apply fourier_ext
  intro x
  rw [f_conv]
  simp only [FourierTransform.fourier_zero,zero_apply]
  by_cases z : 𝓕 (wave φ s) x = 0
  · rw [z,zero_mul]
  have d := offset ok p z
  rw [zero,mul_zero]
  rw [abs_div,abs_of_pos h,abs_sub_comm,abs_of_nonneg (by linarith [pos s.ω,d.1]),
    le_div_iff₀ h]
  linarith [d.1]

theorem middle (p : s.ω.len < I.len) (q : I.len/8 < s.ω.len) :
    s.ω.len = I.len/2 ∨ s.ω.len = I.len/4 := by
  have b := twice p
  by_cases r : s.ω.len = I.len/2
  · exact Or.inl r
  have d := four (show 2*s.ω.len < I.len by by_contra! h;apply r;linarith)
  refine Or.inr ?_
  by_contra e
  have a := twice (show s.ω.parent.parent.len < I.len by
    rw [parent_len,parent_len];by_contra! h;apply e;linarith)
  rw [parent_len,parent_len] at a
  linarith
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Pass

