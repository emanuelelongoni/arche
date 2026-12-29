import Arche.Lessons.Astra.AnaTilesCarleson1.Band
import Arche.Lessons.Astra.AnaTilesCarleson1.Partition

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Cells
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
open Arche.Lessons.Astra.AnaTilesCarleson1.Band Arche.Lessons.Astra.AnaTilesCarleson1.Partition


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem compare_parts (p : T.Nonempty) {F G : ℝ → ℝ} (f : Integrable F) (g : Integrable G)
    (b : ∀ J ∈ parts T, (∫ x in J.box, F x) ≤ ∫ x in J.box, G x) :
    (∫ x, F x) ≤ ∫ x, G x := by
  let S (i : parts T) := i.val.box
  have m : ∀ i, MeasurableSet (S i) := fun _ => measurableSet_Ico
  have d : Pairwise (Disjoint on S) :=
    fun i j h => Partition.disjoint T i.property j.property (fun e => h (Subtype.ext e))
  have a : (⋃ i, S i) = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h : x ∈ ⋃ J ∈ parts T, J.box := by rw [Partition.cover p];trivial
    obtain ⟨J,hJ,hx⟩ := mem_iUnion₂.mp h
    exact mem_iUnion.mpr ⟨⟨J,hJ⟩,hx⟩
  have all {f : ℝ → ℝ} (h : Integrable f) :
      HasSum (fun i => ∫ x in S i, f x) (∫ x, f x) := by
    have r := hasSum_integral_iUnion m d h.integrableOn
    rwa [a,setIntegral_univ] at r
  exact hasSum_le (fun i => b _ i.property) (all f) (all g)

def small (T : Finset Tile) (J : D) := T.filter fun s => s.I.len ≤ 2*J.len
theorem split (φ : Wave) (a : Tile → ℂ) (E : Set ℝ) (ξ : ℝ → ℝ)
    (T : Finset Tile) (J : D) (x : ℝ) :
    sel (packet φ) a E ξ T x =
    sel (packet φ) a E ξ (small T J) x + sel (packet φ) a E ξ (longs T J) x := by
  have d : longs T J = T.filter fun s => ¬s.I.len ≤ 2*J.len := by
    simp only [longs,not_le]
  rw [d]
  exact (Finset.sum_filter_add_sum_filter_not T (fun s => s.I.len ≤ 2*J.len) _).symm
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Cells

