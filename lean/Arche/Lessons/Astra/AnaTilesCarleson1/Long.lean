import Arche.Lessons.Astra.AnaTilesCarleson1.PartialBound
import Arche.Lessons.Astra.AnaTilesCarleson1.Rare
import Arche.Lessons.Astra.AnaTilesCarleson1.Cauchy

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Long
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

def upperSet (T : Finset Tile) (t : Tile) := T.filter (High t)
def lowerSet (T : Finset Tile) (t : Tile) := T.filter fun s => ¬ High t s

theorem upper_tree (p : Tree T t) : Upper (upperSet T t) t :=
  ⟨fun _ h => p _ (Finset.mem_filter.mp h).1,fun _ h => (Finset.mem_filter.mp h).2⟩

theorem split_long (T : Finset Tile) (t : Tile) (φ : Wave) (a : Tile → ℂ) (E : Set ℝ)
    (ξ : ℝ → ℝ) (J : D) (x : ℝ) :
    sel (packet φ) a E ξ (longs T J) x =
      sel (packet φ) a E ξ (longs (upperSet T t) J) x +
      sel (packet φ) a E ξ (longs (lowerSet T t) J) x := by
  have up : longs (upperSet T t) J = (longs T J).filter (High t) := Finset.filter_comm _ _ _
  have dn : longs (lowerSet T t) J = (longs T J).filter fun s => ¬ High t s :=
    Finset.filter_comm _ _ _
  rw [up,dn]
  exact (Finset.sum_filter_add_sum_filter_not (longs T J) (High t) _).symm

def rateA (φ : Wave) := Lower.C φ + 2*errorC φ
def rateB := 2 * major
theorem An (φ : Wave) : 0 ≤ rateA φ :=
  add_nonneg (Lower.Cnn _) (mul_nonneg (by norm_num) (error_nn _))
theorem Bn : 0 ≤ rateB := mul_nonneg (by norm_num) major_nn

def cost (φ : Wave) (σ : ℝ) (g : Wave) (y : ℝ) := rateA φ * σ + rateB * H g y

theorem cost_nn (φ g : Wave) (h : 0 ≤ σ) (y : ℝ) : 0 ≤ cost φ σ g y :=
  add_nonneg (mul_nonneg (An _) h) (mul_nonneg Bn (Hnn g y))

theorem both (ok : Allowed φ) (p : Tree T t) (h : Size T a σ)
    (E : Set ℝ) (ξ : ℝ → ℝ) (hx : x ∈ J.box) (hy : y ∈ J.box) :
    ‖sel (packet φ) a E ξ (longs T J) x‖ ≤ cost φ σ (sumW φ a (upperSet T t)) y := by
  rw [split_long T t]
  have z := PartialBound.upper ok (upper_tree p) h p (Finset.filter_subset _ _) E ξ hx hy
  have sub : longs (lowerSet T t) J ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have w := Lower.lower E ξ φ h p sub
    (fun s hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2) x
  exact (norm_add_le _ _).trans ((add_le_add z w).trans_eq (by unfold cost rateA rateB;ring))

def budget (φ : Wave) (σ m : ℝ) (g : Wave) (I : D) :=
  I.triple.indicator (fun y => M*m*cost φ σ g y)

theorem budget_nn (φ g : Wave) (h : 0 ≤ σ) (d : 0 ≤ m) (I : D) (y : ℝ) :
    0 ≤ budget φ σ m g I y := indicator_nonneg
      (fun z _ => mul_nonneg (mul_nonneg Mpos.le d) (cost_nn φ g h z)) _

theorem cost_int (φ g : Wave) (σ : ℝ) (I : D) : IntegrableOn (cost φ σ g) I.triple :=
  (integrableOn_const measure_Ico_lt_top.ne).add
    ((Hon g measure_Ico_lt_top.ne).const_mul rateB)

theorem budget_int (φ g : Wave) (σ m : ℝ) (I : D) : Integrable (budget φ σ m g I) :=
  (integrable_indicator_iff (show MeasurableSet I.triple from measurableSet_Ico)).mpr
    ((cost_int φ g σ I).const_mul (M*m))
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Long

