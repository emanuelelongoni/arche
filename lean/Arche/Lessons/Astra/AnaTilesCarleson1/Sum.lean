import Arche.Lessons.Astra.AnaTilesCarleson1.Cells
import Arche.Lessons.Astra.AnaTilesCarleson1.LocalLong

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Sum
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
open Arche.Lessons.Astra.AnaTilesCarleson1.Conv
open Arche.Lessons.Astra.AnaTilesCarleson1.Middle
open Arche.Lessons.Astra.AnaTilesCarleson1.Partial
open Arche.Lessons.Astra.AnaTilesCarleson1.Maximal Arche.Lessons.Astra.AnaTilesCarleson1.Dominance Arche.Lessons.Astra.AnaTilesCarleson1.Band
open Arche.Lessons.Astra.AnaTilesCarleson1.Basic Arche.Lessons.Astra.AnaTilesCarleson1.Sparse Arche.Lessons.Astra.AnaTilesCarleson1.Rare Arche.Lessons.Astra.AnaTilesCarleson1.Cauchy
open scoped Classical
open Arche.Lessons.Astra.AnaTilesCarleson1.Long
open Arche.Lessons.Astra.AnaTilesCarleson1.Decay Arche.Lessons.Astra.AnaTilesCarleson1.Cells


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

def total (φ : Wave) := Short.shortC φ * B + M * (3 * rateA φ + rateB * Dmax φ)

theorem total_nn (φ : Wave) : 0 ≤ total φ := add_nonneg
  (mul_nonneg (Short.short_nn _) Bnn)
  (mul_nonneg Mpos.le (add_nonneg (mul_nonneg (by norm_num) (An _)) (mul_nonneg Bn (Dnn _))))

theorem long_sum (ok : Allowed φ) (p : Tree T t) (h : Size T a σ) (hm : 0 ≤ m) :
    (∫ y, budget φ σ m (sumW φ a (upperSet T t)) t.I y) ≤
      M * (3*rateA φ + rateB*Dmax φ) * σ * m * t.I.len := by
  let g := sumW φ a (upperSet T t)
  have f : volume t.I.triple ≠ ∞ := measure_Ico_lt_top.ne
  have b := maximal_tree ok (upper_tree p) h (show upperSet T t ⊆ T from Finset.filter_subset _ _)
  rw [budget,integral_indicator (show MeasurableSet t.I.triple from measurableSet_Ico),
    integral_const_mul]
  unfold Long.cost
  rw [integral_add (integrableOn_const f) ((Hon g f).const_mul rateB),setIntegral_const,
    smul_eq_mul,wide_vol,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left b Bn))
    (mul_nonneg Mpos.le hm)).trans_eq ?_
  ring

theorem subtotal (ok : Allowed φ) (he : MeasurableSet E) (r : Measurable ξ)
    (h : Size T a σ) (q : Mass T E ξ m) (tr : Tree T t)
    (less : ∀ s ∈ T, s.I.len < t.I.len) :
    (∫ x, ‖sel (packet φ) a E ξ T x‖) ≤ total φ * σ * m * t.I.len := by
  rcases T.eq_empty_or_nonempty with z|w
  · rw [z]
    simp only [sel,Finset.sum_empty,norm_zero,integral_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (total_nn _) h.1) q.1) (pos _).le
  let g := sumW φ a (upperSet T t)
  let F (y : ℝ) := Short.shortC φ * σ * m * bell t.I y
  let G := budget φ σ m g t.I
  have f : Integrable F := (bell_int _).const_mul _
  have j : Integrable G := budget_int _ _ _ _ _
  calc
    _ ≤ ∫ y, F y + G y := by
      refine Cells.compare_parts w (sum_int φ a he r T).norm (f.add j) fun J p => ?_
      rw [integral_add f.integrableOn j.integrableOn]
      have i (U) := (sum_int φ a he r U).norm.integrableOn (s := J.box)
      refine le_trans (b := ∫ x in J.box, ‖sel (packet φ) a E ξ (small T J) x‖ +
          ‖sel (packet φ) a E ξ (longs T J) x‖) ?_ ?_
      · apply integral_mono (i T) ((i _).add (i _))
        intro x
        dsimp only [Pi.add_apply]
        rw [Cells.split φ a E ξ T J x];exact norm_add_le _ _
      rw [integral_add (i _) (i _)]
      exact add_le_add (Short.short φ he r h q tr p.1 (Finset.filter_subset _ _)
        (fun _ hs => (Finset.mem_filter.mp hs).2)) (LocalLong.cell ok he r h q tr less p)
    _ ≤ _ := by
      rw [integral_add f j]
      refine (add_le_add (le_refl (∫ y, F y)) (long_sum ok tr h q.1)).trans_eq ?_
      unfold F
      rw [integral_const_mul,integral_bell,total];ring
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Sum

