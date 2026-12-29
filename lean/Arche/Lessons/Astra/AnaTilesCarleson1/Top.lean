import Arche.Lessons.Astra.AnaTilesCarleson1.Basic

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Top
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
open Arche.Lessons.Astra.AnaTilesCarleson1.Norms
open Arche.Lessons.Astra.AnaTilesCarleson1.Bounds
open Arche.Lessons.Astra.AnaTilesCarleson1.Basic


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem strict_top (p : Tree T t) (s : Tile) (hs : s ∈ T.erase t) :
    s.I.len < t.I.len := by
  obtain ⟨d,w⟩ := Finset.mem_erase.mp hs
  exact lt_of_le_of_ne (len_le (p s w).1) (fun u => d (top_eq (p s w) u))

theorem erase_size (t : Tile) (p : Size T a σ) : Size (T.erase t) a σ :=
  ⟨p.1,fun U b => p.2 U (b.trans (Finset.erase_subset _ _))⟩

theorem erase_mass (t : Tile) (p : Mass T E ξ m) : Mass (T.erase t) E ξ m :=
  ⟨p.1,fun s h => p.2 s (Finset.mem_of_mem_erase h)⟩

theorem single_top (φ : Wave) (he : MeasurableSet E) (r : Measurable ξ)
    (h : Size T a σ) (q : Mass T E ξ m) (p : t ∈ T) :
    (∫ x, ‖(active E ξ t).indicator (piece (packet φ) a t) x‖) ≤
      A φ * σ * m * t.I.len := by
  have b := Basic.one φ he r h q p MeasurableSet.univ zero_le_one
    (fun x _ => div_le_self zero_le_one (one_le_pow₀ (slow_ge _ _)))
  rw [setIntegral_univ] at b
  exact b.trans_eq (by ring)
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Top

