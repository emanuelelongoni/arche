import Arche.Lessons.Astra.AnaTilesCarleson1.Nested
import Arche.Lessons.Astra.AnaTilesCarleson1.Halves

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Order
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem ωlen (s : Tile) : s.ω.len = s.I.len⁻¹ := by
  rw [← one_div,eq_div_iff (pos _).ne',mul_comm,s.area]

theorem rev : s.ω.len ≤ t.ω.len ↔ t.I.len ≤ s.I.len := by
  rw [ωlen,ωlen,inv_le_inv₀ (pos _) (pos _)]

theorem reflex (s : Tile) : Under s s := ⟨Subset.rfl,Subset.rfl⟩

theorem freq (h : Under s t) : t.ω.second.mid ∈ s.ω.box :=
  h.2 (high _ (center _))

theorem halves_at (h : Under s t) :
    t.ω.second.box ⊆ s.ω.first.box ∨ High t s := by
  have b := len_le h.2
  rcases halves (freq h) with f|f
  · exact Or.inl (nest (by rw [leftLen,rightLen];linarith) (center _) f)
  · exact Or.inr (nest (by rw [rightLen,rightLen];linarith) (center _) f)

theorem ωsame (p : Under s t) (q : Under u t) (a : s.I.len = u.I.len) : s.ω = u.ω :=
  same (by rw [ωlen,ωlen,a]) (freq p) (freq q)

theorem top_eq (p : Under s t) (a : s.I.len = t.I.len) : s = t :=
  Tile.ext (same a (left _) (p.1 (left _))) (ωsame p (reflex t) a)

theorem time_separated (p : Under s t) (q : Under u t) (a : s.I.len = u.I.len)
    (b : s ≠ u) : Disjoint s.I.box u.I.box := by
  by_contra v
  obtain ⟨x,h,g⟩ := Set.not_disjoint_iff.mp v
  exact b (Tile.ext (same a h g) (ωsame p q a))

theorem upper_chain (p : High t s) (q : Under u t) (h : u.ω.len < s.ω.len) :
    u.ω.box ⊆ s.ω.second.box :=
  nest (by rw [rightLen];linarith [twice h]) (freq q) (p (center _))

theorem lower_chain (p : Under s t) (hp : ¬High t s) (q : Under u t)
    (h : u.ω.len < s.ω.len) : u.ω.box ⊆ s.ω.first.box :=
  nest (by rw [leftLen];linarith [twice h]) (freq q)
    ((halves_at p).resolve_right hp (center _))

theorem unique_scale (p : Under s t) (hp : ¬High t s) (q : Under u t) (hq : ¬High t u)
    (r : x ∈ s.ω.second.box) (z : x ∈ u.ω.second.box) : s.I.len = u.I.len := by
  rcases lt_trichotomy u.ω.len s.ω.len with l|l|l
  · exact (separate (lower_chain p hp q l (high _ z)) r).elim
  · exact le_antisymm (rev.mp l.le) (rev.mp l.ge)
  · exact (separate (lower_chain q hq p l (high _ r)) z).elim

theorem size_one (h : Size T a σ) (p : s ∈ T) : ‖a s‖ ≤ σ * Real.sqrt s.I.len := by
  have singleton : Upper {s} s := by
    constructor
    · intro u hu;rw [Finset.mem_singleton.mp hu];exact reflex _
    intro u hu;rw [Finset.mem_singleton.mp hu];exact Subset.rfl
  have q := h.2 _ (Finset.singleton_subset_iff.mpr p) _ singleton
  rw [Finset.sum_singleton] at q
  exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt (pos _).le];exact q)
    (mul_nonneg h.1 (Real.sqrt_nonneg _))
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Order

