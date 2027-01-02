import Arche.Lessons.Astra.AnaTilesCarleson1.ScaleEnergy
import Arche.Lessons.Astra.AnaTilesCarleson1.Lengths

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Ortho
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
open Arche.Lessons.Astra.AnaTilesCarleson1.Scale
open scoped Classical
open Arche.Lessons.Astra.AnaTilesCarleson1.Packets
open Arche.Lessons.Astra.AnaTilesCarleson1.ScaleEnergy Arche.Lessons.Astra.AnaTilesCarleson1.Lengths


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

def atLength (T : Finset Tile) (l : ℝ) := T.filter fun s => s.I.len = l

theorem hit (ok : Allowed φ) (p : 𝓕 (sumW φ a (atLength T y)) x ≠ 0) :
    ∃ s ∈ T, s.I.len = y ∧ x ∈ s.ω.first.box := by
  by_contra! h
  apply p
  rw [f_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  obtain ⟨b,e⟩ := Finset.mem_filter.mp hs
  have z : 𝓕 (wave φ s) x = 0 := by
    by_contra d
    exact h s b e (low_support ok d)
  rw [z,mul_zero]

theorem unique (p : Upper T t) (h : s ∈ T) (d : u ∈ T)
    (b : x ∈ s.ω.first.box) (c : x ∈ u.ω.first.box) : s.I.len = u.I.len := by
  rcases lt_trichotomy u.ω.len s.ω.len with l|l|l
  · exact (separate b (upper_chain (p.2 _ h) (p.1 _ d) l (low _ c))).elim
  · exact le_antisymm (rev.mp l.le) (rev.mp l.ge)
  · exact (separate c (upper_chain (p.2 _ d) (p.1 _ h) l (low _ b))).elim

theorem split (ok : Allowed φ) (p : Upper T t) (a : Tile → ℂ) (x : ℝ) :
    ‖𝓕 (sumW φ a T) x‖^2 = ∑ l ∈ lengths T, ‖𝓕 (sumW φ a (atLength T l)) x‖^2 := by
  have all : 𝓕 (sumW φ a T) x = ∑ l ∈ lengths T, 𝓕 (sumW φ a (atLength T l)) x := by
    simp only [f_sum,atLength]
    exact over_lengths T _
  rw [all]
  by_cases z : ∀ l ∈ lengths T, 𝓕 (sumW φ a (atLength T l)) x = 0
  · rw [Finset.sum_eq_zero z,Finset.sum_eq_zero (s := lengths T)
      (f := fun l => ‖𝓕 (sumW φ a (atLength T l)) x‖^2)
      (fun l hl => by simp [z l hl])];simp
  push Not at z
  obtain ⟨l,hl,n⟩ := z
  obtain ⟨s,hs,e,c⟩ := hit ok n
  have w (j) (_ : j ∈ lengths T) (d : j ≠ l) : 𝓕 (sumW φ a (atLength T j)) x = 0 := by
    by_contra q
    obtain ⟨u,hu,f,g⟩ := hit ok q
    exact d (f.symm.trans ((unique p hu hs g c).trans e))
  rw [Finset.sum_eq_single_of_mem l hl w,Finset.sum_eq_single_of_mem l hl
    (fun j hj d => by simp [w j hj d])]

/-- Packet synthesis estimate for every upper tree. -/
theorem upper_energy (ok : Allowed φ) (p : Upper T t) (a : Tile → ℂ) :
    (∫ x, ‖sumW φ a T x‖^2) ≤ energyC φ * ∑ s ∈ T, ‖a s‖^2 := by
  rw [← SchwartzMap.integral_norm_sq_fourier]
  simp_rw [split ok p]
  rw [integral_finsetSum _ (fun _ _ => square_int _),over_lengths T,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [SchwartzMap.integral_norm_sq_fourier]
  exact scale_energy φ a (t := t) (fun s hs => p.1 s (Finset.mem_filter.mp hs).1)
    (l := l) (fun s hs => (Finset.mem_filter.mp hs).2)
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Ortho

