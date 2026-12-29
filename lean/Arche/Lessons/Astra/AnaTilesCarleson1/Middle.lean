import Arche.Lessons.Astra.AnaTilesCarleson1.Conv
import Arche.Lessons.Astra.AnaTilesCarleson1.Pass
import Arche.Lessons.Astra.AnaTilesCarleson1.Lower

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Middle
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

def loSet (T : Finset Tile) (I : D) := T.filter fun s => s.ω.len < I.len
def midSet (T : Finset Tile) (I : D) := (loSet T I).filter fun s => I.len/8 < s.ω.len

theorem band (φ : Wave) (sz : Size T a σ) (q : Tree T t)
    (b : U ⊆ T) {l : ℝ} (p : ∀ s ∈ U, s.ω.len = l) (x : ℝ) :
    ‖sumW φ a U x‖ ≤ Lower.C φ * σ := by
  have c (s) (h : s ∈ U) : s.I.len = l⁻¹ := by rw [← p s h,ωlen,inv_inv]
  rw [as_sum]
  exact (norm_sum_le _ _).trans (Lower.scale φ sz q b c x)

theorem mid_bound (φ : Wave) (sz : Size T a σ) (q : Tree T t)
    (b : U ⊆ T) (I : D) (x : ℝ) :
    ‖sumW φ a (midSet U I) x‖ ≤ 2*Lower.C φ*σ := by
  let V := midSet U I
  let p (s : Tile) := s.ω.len = I.len/2
  have v : V ⊆ U := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have f : ∀ s ∈ V.filter (fun s => ¬p s), s.ω.len = I.len/4 := by
    intro s h
    obtain ⟨c,d⟩ := Finset.mem_filter.mp h
    obtain ⟨u,w⟩ := Finset.mem_filter.mp c
    exact (Pass.middle (Finset.mem_filter.mp u).2 w).resolve_left d
  have e : sumW φ a (midSet U I) =
      sumW φ a (V.filter p) + sumW φ a (V.filter fun s => ¬p s) :=
    (Finset.sum_filter_add_sum_filter_not V p _).symm
  have h := band φ sz q ((Finset.filter_subset p V).trans (v.trans b)) (l := I.len/2)
    (fun s hs => (Finset.mem_filter.mp hs).2) x
  have w := band φ sz q ((Finset.filter_subset _ V).trans (v.trans b)) f x
  rw [e,add_apply]
  exact (norm_add_le _ _).trans (by linarith)
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Middle

