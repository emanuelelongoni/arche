import Arche.Lessons.Astra.AnaTilesCarleson1.Scale
import Arche.Lessons.Astra.AnaTilesCarleson1.Partition

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Distance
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
open Arche.Lessons.Astra.AnaTilesCarleson1.Order Arche.Lessons.Astra.AnaTilesCarleson1.Partition
open Arche.Lessons.Astra.AnaTilesCarleson1.Decay


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem carry (g : Good T J) (p : s ∈ T) (h : x ∈ J.box) (z : y ∈ J.box) :
    slow s.I y ≤ 2 * slow s.I x := by
  have b := pos s.I
  unfold slow;field_simp
  linarith [avoids g p h,abs_sub_le y x s.I.mid,close z h]

theorem carry_top (g : Good T J) (u : Tree T t) (p : s ∈ T) (h : x ∈ J.box) (z : y ∈ J.box) :
    slow t.I y ≤ 2 * slow s.I x := by
  have b := pos s.I
  have d := pos t.I
  have c := near ((u s p).1 (center _))
  have a : |y-t.I.mid| ≤ 2*|x-s.I.mid|+t.I.len := by
    linarith [avoids g p h,abs_sub_le y x s.I.mid,close z h,len_le (u s p).1,
      abs_sub_le y s.I.mid t.I.mid]
  have e := div_le_div_of_nonneg_left (abs_nonneg (x-s.I.mid)) b (len_le (u s p).1)
  have f := (div_le_div_iff_of_pos_right d).mpr a
  rw [add_div,div_self d.ne',mul_div_assoc] at f
  unfold slow;linarith

/-- Two powers to sum the translates and two for the top. This
sums the near and far estimates with one integrable majorant. -/
theorem split_decay (g : Good T J) (u : Tree T t) (p : s ∈ T) (h : x ∈ J.box) (z : y ∈ J.box) :
    1/(slow s.I x)^10 ≤ 16 * bell s.I J.mid * bell t.I y := by
  have v := bell_pos s.I J.mid
  have e := bell_pos t.I y
  have q := bell_pos s.I x
  have a : bell s.I x ≤ 4 * bell s.I J.mid :=
    Scale.compare (slow_pos s.I x) (slow_pos _ _) (carry g p h (center _))
  have b : bell s.I x ≤ 4 * bell t.I y :=
    Scale.compare (slow_pos s.I x) (slow_pos _ _) (carry_top g u p h z)
  have c := mul_le_mul a b q.le (by positivity)
  calc
    _ ≤ 1/(slow s.I x)^4 :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos (slow_pos _ _) _)
        (pow_le_pow_right₀ (slow_ge _ _) (by decide))
    _ = bell s.I x * bell s.I x := by unfold bell;ring
    _ ≤ _ := by linarith
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Distance

