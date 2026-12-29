import Arche.Lessons.Astra.AnaTilesCarleson1.Dominance
import Arche.Lessons.Astra.AnaTilesCarleson1.Band

namespace Arche.Lessons.Astra.AnaTilesCarleson1.PartialBound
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem low_bound (ok : Allowed φ) (p : Upper U t) (h : Size T a σ) (q : Tree T t)
    (b : U ⊆ T) (lt : I.len ≤ (threshold J).len) (hx : x ∈ J.box) (hy : y ∈ J.box) :
    ‖sumW φ a (loSet U I) x‖ ≤ errorC φ*σ + major * H (sumW φ a U) y := by
  rw [width] at lt
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (approximate ok p h q b I x)
    (Dominance.maximal _ (pos I) lt hx hy _))

/-- The estimate is simultaneous for the evaluation point and
every center in the same partition cell. -/
theorem upper (ok : Allowed φ) (p : Upper U t) (h : Size T a σ) (q : Tree T t)
    (b : U ⊆ T) (E : Set ℝ) (ξ : ℝ → ℝ) (hx : x ∈ J.box) (hy : y ∈ J.box) :
    ‖sel (packet φ) a E ξ (longs U J) x‖ ≤
      2 * (errorC φ*σ + major * H (sumW φ a U) y) := by
  rcases Band.interval p φ a E ξ x J with z|⟨I,lt,u⟩
  · rw [z,norm_zero]
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (error_nn _) h.1) (mul_nonneg major_nn (Hnn _ _)))
  rw [u,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (low_bound ok p h q b le_rfl hx hy)
    (low_bound ok p h q b lt hx hy))
end
end Arche.Lessons.Astra.AnaTilesCarleson1.PartialBound

