import Arche.Lessons.Astra.AnaTilesCarleson1.Grid

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Nested
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid


variable {I J K : D} {x y : ℝ} {a b k : ℤ}

theorem nest (h : I.len ≤ J.len) (p : x ∈ I.box) (q : x ∈ J.box) : I.box ⊆ J.box := by
  apply Ico_subset_Ico
  · obtain ⟨z,hz⟩ := grid h J.j
    change J.lo = _ at hz
    by_contra! a
    have := cut z (a.trans_eq hz)
    linarith [p.2,q.1]
  · obtain ⟨z,hz⟩ := grid h (J.j+1)
    have eq : J.hi = (z:ℝ)*I.len := by
      unfold D.hi D.lo;rw [← hz];push_cast;ring
    exact (cut z ((p.1.trans_lt q.2).trans_eq eq)).trans_eq eq.symm

theorem same (h : I.len = J.len) (p : x ∈ I.box) (q : x ∈ J.box) : I = J := by
  have a := (sub (nest h.le p q)).1
  have b := (sub (nest h.ge q p)).1
  apply D.ext
  · exact le_antisymm (le_iff.mp h.le) (le_iff.mp h.ge)
  have f := le_antisymm b a
  rw [D.lo,D.lo,h] at f
  exact_mod_cast mul_right_cancel₀ (pos J).ne' f

theorem parent_len (I : D) : I.parent.len = 2*I.len := by
  change (2:ℝ)^(I.k+1) = 2*(2:ℝ)^I.k
  rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0),mul_comm]

theorem parent_mem (I : D) : I.box ⊆ I.parent.box :=
  nest (by rw [parent_len];linarith [pos I]) (left I) (level _ _)
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Nested

