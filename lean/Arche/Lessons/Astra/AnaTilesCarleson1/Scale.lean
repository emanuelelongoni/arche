import Arche.Lessons.Astra.AnaTilesCarleson1.Order
import Arche.Lessons.Astra.AnaTilesCarleson1.Decay

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Scale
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem compare {A C : ℝ} (p : 0 < A) (q : 0 < C) (h : C ≤ 2*A) :
    1/A^2 ≤ 4*(1/C^2) := by
  field_simp
  nlinarith [sq_nonneg (2*A-C)]

theorem spread (p : y ∈ I.box) (x : ℝ) :
    bell I x ≤ 4 * base ((y-x)/I.len) := by
  have b := pos I
  apply compare (slow_pos I x) (by positivity)
  rw [abs_div,abs_of_pos b,slow]
  have u : |y-x| ≤ I.len/2 + |x-I.mid| := by
    rw [abs_sub_comm y x,add_comm]
    exact (abs_sub_le _ I.mid _).trans (add_le_add le_rfl (by rw [abs_sub_comm];exact near p))
  field_simp;linarith [abs_nonneg (x-I.mid)]

/-- Intervals at a common scale are disjoint. Spread the value
of each bump over its own interval to sum the tails. -/
theorem one_scale {l : ℝ} (h : Tree T t) (u : ∀ s ∈ T, s.I.len = l) (x : ℝ) :
    ∑ s ∈ T, bell s.I x ≤ 4 * B := by
  rcases T.eq_empty_or_nonempty with z|⟨s,hs⟩
  · rw [z,Finset.sum_empty];exact mul_nonneg (by norm_num) Bnn
  have p := (pos s.I).trans_eq (u s hs)
  let F (y : ℝ) := 4 * base ((y-x)/l)
  have f : Integrable F := ((base_int.comp_div p.ne').comp_sub_right x).const_mul _
  have d : (T : Set Tile).PairwiseDisjoint (fun s => s.I.box) :=
    fun s ps u' pu b => time_separated (h s ps) (h u' pu) ((u s ps).trans (u u' pu).symm) b
  apply le_of_mul_le_mul_left _ p
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ s ∈ T, ∫ y in s.I.box, F y := by
      refine Finset.sum_le_sum fun r hr => ?_
      rw [← u r hr,← vol r.I,← smul_eq_mul,← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const (measure_Ico_lt_top.ne)) f.integrableOn
        measurableSet_Ico (fun y hy => ?_)
      unfold F
      rw [← u r hr]
      exact spread hy x
    _ = ∫ y in ⋃ s ∈ T, s.I.box, F y :=
      (integral_biUnion_finset T (s := fun s => s.I.box) (fun _ _ => measurableSet_Ico)
        d (fun _ _ => f.integrableOn)).symm
    _ ≤ ∫ y, F y := setIntegral_le_integral f
      (Eventually.of_forall fun _ => mul_nonneg (by norm_num) (base_pos _).le)
    _ = _ := by unfold F;rw [integral_const_mul,integral_dilate p];ring
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Scale

