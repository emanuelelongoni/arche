import Arche.Lessons.Astra.AnaTilesCarleson1.Partial

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Band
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

open scoped Classical

def threshold (J : D) : D := ⟨-J.parent.k,0⟩
def longs (T : Finset Tile) (J : D) := T.filter fun s => 2*J.len < s.I.len
theorem width (J : D) : (threshold J).len = (2*J.len)⁻¹ := by
  change (2:ℝ)^(-J.parent.k) = _
  rw [zpow_neg,← parent_len];rfl

theorem long_iff : 2*J.len < s.I.len ↔ s.ω.len < (threshold J).len := by
  rw [width,ωlen,inv_lt_inv₀ (pos _) (by linarith [pos J])]

theorem persists (p : Upper U t) (b : u ∈ U) (d : s ∈ U)
    (l : s.ω.len ≤ u.ω.len) (q : x ∈ active E ξ s) : x ∈ active E ξ u := by
  refine ⟨q.1,?_⟩
  rcases l.eq_or_lt with f|f
  · have e := same f (freq (p.1 _ d)) (freq (p.1 _ b))
    rw [← e];exact q.2
  exact upper_chain (p.2 _ b) (p.1 _ d) f (high _ q.2)

theorem interval (p : Upper U t) (φ : Wave) (a : Tile → ℂ) (E : Set ℝ)
    (ξ : ℝ → ℝ) (x : ℝ) (J : D) :
    sel (packet φ) a E ξ (longs U J) x = 0 ∨
    ∃ I : D, I.len ≤ (threshold J).len ∧
      sel (packet φ) a E ξ (longs U J) x =
      sumW φ a (loSet U (threshold J)) x - sumW φ a (loSet U I) x := by
  rw [Lower.selected]
  let V := (longs U J).filter fun s => x ∈ active E ξ s
  change (∑ s ∈ V, piece _ _ s _) = _ ∨ ∃ _, _ ∧ (∑ s ∈ V, piece _ _ s _) = _
  rcases V.eq_empty_or_nonempty with z|w
  · exact Or.inl (by rw [z,Finset.sum_empty])
  obtain ⟨s,hs,min⟩ := V.exists_min_image (fun u => u.ω.len) w
  have memV (r : Tile) : r ∈ V ↔ (r ∈ U ∧ r.ω.len < (threshold J).len) ∧ x ∈ active E ξ r := by
    simp only [V,longs,Finset.mem_filter,long_iff]
  obtain ⟨⟨d,l⟩,q⟩ := (memV s).mp hs
  have sub : loSet U s.ω ⊆ loSet U (threshold J) := by
    intro r hr
    obtain ⟨b,e⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨b,e.trans l⟩
  have eq : V = loSet U (threshold J) \ loSet U s.ω := by
    ext r
    rw [memV,Finset.mem_sdiff]
    simp only [loSet,Finset.mem_filter]
    constructor
    · exact fun hr => ⟨hr.1,fun v => (min _ ((memV r).mpr hr)).not_gt v.2⟩
    · rintro ⟨b,e⟩
      exact ⟨b,persists p b.1 d (le_of_not_gt fun a => e ⟨b.1,a⟩) q⟩
  right
  refine ⟨s.ω,l.le,?_⟩
  rw [eq,as_sum,as_sum]
  exact eq_sub_of_add_eq (Finset.sum_sdiff sub)
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Band

