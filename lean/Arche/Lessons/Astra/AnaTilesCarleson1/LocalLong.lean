import Arche.Lessons.Astra.AnaTilesCarleson1.Long
import Arche.Lessons.Astra.AnaTilesCarleson1.Geometry
import Arche.Lessons.Astra.AnaTilesCarleson1.Short

namespace Arche.Lessons.Astra.AnaTilesCarleson1.LocalLong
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem supported_integral {G : Set ℝ} (g : MeasurableSet G) (sub : G ⊆ J.box)
    {F : ℝ → ℂ} (i : Integrable F) (z : ∀ x ∈ J.box, x ∉ G → F x = 0)
    {c : ℝ} (p : ∀ x ∈ J.box, ‖F x‖ ≤ c) :
    (∫ x in J.box, ‖F x‖) ≤ volume.real G * c := by
  have f : volume G ≠ ∞ := ((measure_mono sub).trans_lt measure_Ico_lt_top).ne
  calc
    _ = ∫ x in J.box, G.indicator (fun y => ‖F y‖) x := by
      refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      by_cases h : x ∈ G
      · rw [indicator_of_mem h]
      rw [indicator_of_notMem h,z x hx h,norm_zero]
    _ ≤ _ := by
      rw [setIntegral_indicator g,inter_eq_right.mpr sub,← smul_eq_mul,← setIntegral_const]
      exact setIntegral_mono_on i.norm.integrableOn (integrableOn_const f) g (fun x hx => p x (sub hx))

theorem cell (ok : Allowed φ) (he : MeasurableSet E) (r : Measurable ξ)
    (h : Size T a σ) (q : Mass T E ξ m) (tr : Tree T t)
    (less : ∀ s ∈ T, s.I.len < t.I.len) (p : J ∈ parts T) :
    (∫ x in J.box, ‖sel (packet φ) a E ξ (longs T J) x‖) ≤
      ∫ y in J.box, budget φ σ m (sumW φ a (upperSet T t)) t.I y := by
  let g := sumW φ a (upperSet T t)
  refine Short.integrate J _ _ (budget_int φ g σ m t.I).integrableOn ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet J.box from measurableSet_Ico)] with y hy
  rcases (longs T J).eq_empty_or_nonempty with z|⟨s,hs⟩
  · rw [z]
    simp only [sel,Finset.sum_empty,norm_zero,integral_zero]
    exact mul_nonneg (budget_nn φ g h.1 q.1 t.I y) (pos _).le
  obtain ⟨d,l⟩ := Finset.mem_filter.mp hs
  obtain ⟨G,mg,sub,v,f⟩ := rare he r q tr p d l
  have b (s) (z : s ∈ longs T J) := f s (Finset.mem_filter.mp z).1 (Finset.mem_filter.mp z).2
  have incl := Geometry.long_inside tr p (less _ d) l
  rw [budget,indicator_of_mem (incl hy)]
  refine (supported_integral mg sub (sum_int φ a he r _) (fun _ hx no => off φ a b hx no)
    (fun _ hx => both ok tr h E ξ hx hy)).trans ?_
  exact (mul_le_mul_of_nonneg_right v (cost_nn φ g h.1 y)).trans_eq (by ring)
end
end Arche.Lessons.Astra.AnaTilesCarleson1.LocalLong

