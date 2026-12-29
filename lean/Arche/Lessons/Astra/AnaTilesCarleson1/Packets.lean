import Arche.Lessons.Astra.AnaTilesCarleson1.Fourier
import Arche.Lessons.Astra.AnaTilesCarleson1.Order

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Packets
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

def wave (φ : Wave) (s : Tile) : Wave :=
  (Real.sqrt s.I.len : ℂ)⁻¹ •
    modulate s.ω.first.mid (shift s.I.mid (dilation (pos s.I) φ))

def sumW (φ : Wave) (a : Tile → ℂ) (T : Finset Tile) : Wave :=
  ∑ s ∈ T, a s • wave φ s

theorem as_packet (φ : Wave) (s : Tile) (x : ℝ) : wave φ s x = packet φ s x := by
  rw [wave,smul_apply,modulation,translate,dilate,smul_eq_mul,packet,mul_assoc]

theorem as_sum (φ : Wave) (a : Tile → ℂ) (T : Finset Tile) (x : ℝ) :
    sumW φ a T x = synth (packet φ) a T x := by
  simp only [sumW,sum_apply,smul_apply,smul_eq_mul,as_packet,synth,piece]

theorem f_sum (φ : Wave) (a : Tile → ℂ) (T : Finset Tile) (x : ℝ) :
    𝓕 (sumW φ a T) x = ∑ s ∈ T, a s * 𝓕 (wave φ s) x := by
  simp only [sumW,FourierTransform.fourier_sum,FourierTransform.fourier_smul,sum_apply,
    smul_apply,smul_eq_mul]

theorem packet_support (ok : Allowed φ) (p : 𝓕 (wave φ s) x ≠ 0) :
    |x-s.ω.first.mid| ≤ s.ω.len/10 := by
  rw [wave,FourierTransform.fourier_smul,smul_apply,f_modulate,
    f_shift,f_dilate] at p
  by_contra! h
  have b := pos s.I
  have a : 1/10 < |s.I.len*(x-s.ω.first.mid)| := by
    rw [abs_mul,abs_of_pos b]
    have z := mul_lt_mul_of_pos_left h b
    rw [← mul_div_assoc,s.area] at z
    exact z
  exact p (by rw [ok.2.2 _ a];simp)

theorem low_support (ok : Allowed φ) (p : 𝓕 (wave φ s) x ≠ 0) : x ∈ s.ω.first.box := by
  have a := abs_le.mp (packet_support ok p)
  rw [D.box,D.hi,leftLen]
  rw [D.mid,leftLen] at a
  constructor <;> linarith [pos s.ω,a.1,a.2]

theorem offset (ok : Allowed φ) (q : High t s) (p : 𝓕 (wave φ s) x ≠ 0) :
    (3/20)*s.ω.len ≤ t.ω.second.mid-x ∧ t.ω.second.mid-x ≤ (17/20)*s.ω.len := by
  have a := packet_support ok p
  rw [quarters,abs_le] at a
  have b := q (center _)
  rw [D.box,rightStart,rightEnd,D.mid,D.hi] at b
  constructor <;> linarith [b.1,b.2,a.1,a.2]
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Packets

