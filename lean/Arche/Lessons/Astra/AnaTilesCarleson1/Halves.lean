import Arche.Lessons.Astra.AnaTilesCarleson1.Grid

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Halves
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid


variable {I J K : D} {x y : ℝ} {a b k : ℤ}

theorem leftLen (I : D) : I.first.len = I.len/2 := by
  change (2:ℝ)^(I.k-1) = (2:ℝ)^I.k/2
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]

theorem rightLen (I : D) : I.second.len = I.len/2 := leftLen I
theorem leftStart (I : D) : I.first.lo = I.lo := by
  rw [D.lo,leftLen];change ((↑(2*I.j:ℤ)):ℝ)*_ = _
  unfold D.lo;push_cast;ring
theorem leftEnd (I : D) : I.first.hi = I.mid := by rw [D.hi,leftStart,leftLen];rfl
theorem rightStart (I : D) : I.second.lo = I.mid := by
  rw [D.lo,rightLen];change ((↑(2*I.j+1:ℤ)):ℝ)*_ = _
  unfold D.mid D.lo;push_cast;ring
theorem rightEnd (I : D) : I.second.hi = I.hi := by
  rw [D.hi,rightStart,rightLen];unfold D.mid D.hi;ring
theorem low (I : D) : I.first.box ⊆ I.box := by
  rw [D.box,leftStart,leftEnd];exact Ico_subset_Ico le_rfl (center I).2.le
theorem high (I : D) : I.second.box ⊆ I.box := by
  rw [D.box,rightStart,rightEnd];exact Ico_subset_Ico (center I).1 le_rfl
theorem halves (h : x ∈ I.box) : x ∈ I.first.box ∨ x ∈ I.second.box := by
  rw [D.box,D.box,leftStart,leftEnd,rightStart,rightEnd]
  exact (lt_or_ge x I.mid).imp (fun a => ⟨h.1,a⟩) (fun a => ⟨a,h.2⟩)
theorem separate (p : x ∈ I.first.box) (q : x ∈ I.second.box) : False := by
  have a := p.2
  have b := q.1
  rw [leftEnd] at a
  rw [rightStart] at b
  exact a.not_ge b
theorem quarters (I : D) : I.first.mid = I.lo + I.len/4 := by
  rw [D.mid,leftStart,leftLen];ring
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Halves

