import Arche.Lessons.Astra.AnaTilesCarleson1.Middle

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Partial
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem difference (ok : Allowed φ) (p : Upper T t) (I : D) (a : Tile → ℂ) :
    conv t.ω.second.mid (pos I) (sumW φ a T) - sumW φ a (loSet T I) =
    conv t.ω.second.mid (pos I) (sumW φ a (midSet T I)) - sumW φ a (midSet T I) := by
  let F (s : Tile) := a s • conv t.ω.second.mid (pos I) (wave φ s)
  have d : ∑ s ∈ T, F s = ∑ s ∈ loSet T I, F s := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro s hs no
    have le : I.len ≤ s.ω.len := le_of_not_gt (fun z => no (Finset.mem_filter.mpr ⟨hs,z⟩))
    simp [F,Pass.stop ok (p.2 _ hs) (pos I) le]
  unfold sumW
  rw [conv_lin,conv_lin,d,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro s hs no
  have b : s.ω.len ≤ I.len/8 := le_of_not_gt (fun z => no (Finset.mem_filter.mpr ⟨hs,z⟩))
  unfold F
  rw [Pass.pass ok (p.2 s (Finset.mem_filter.mp hs).1) (pos I) b,sub_self]

def errorC (φ : Wave) := 2*Lower.C φ*(L+1)
theorem error_nn (φ : Wave) : 0 ≤ errorC φ := by
  have := Lower.Cnn φ;have := Lnn;unfold errorC;positivity

/-- Step 7, transition scales. Sum the packet majorants at each of
the two scales first, then integrate them against the absolute kernel. -/
theorem approximate (ok : Allowed φ) (p : Upper U t) (h : Size T a σ) (q : Tree T t)
    (b : U ⊆ T) (I : D) (x : ℝ) :
    ‖sumW φ a (loSet U I) x - conv t.ω.second.mid (pos I) (sumW φ a U) x‖ ≤ errorC φ*σ := by
  have d := congrArg (fun w : Wave => w x) (difference ok p I a)
  simp only [sub_apply] at d
  rw [norm_sub_rev,d]
  have c := mid_bound φ h q b I
  exact (norm_sub_le _ _).trans ((add_le_add (uniform _ (pos I) _ x c) (c x)).trans_eq
    (by unfold errorC;ring))
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Partial

