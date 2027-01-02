import Arche.Lessons.Astra.AnaLengthAnalysis1.Shared
import Arche.Lessons.LebesgueMeasure.Existence

namespace Arche.Lessons.Astra.AnaLengthAnalysis1.OpenOutside
open MeasureTheory Set Metric Filter Topology Shared
open Arche.Lessons.LebesgueMeasure.Existence
open scoped ENNReal
noncomputable section
variable {n : ℕ}
local notation "V" => Fin n → ℝ

-- The outward half of the box enlargement in LebesgueMeasure.Existence.approx.
private lemma enlarge {s : Set V} (h : Box s) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ B, s ⊆ B ∧ IsOpen B ∧ Box B ∧ volume B ≤ volume s + ε := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨∅,Subset.rfl,isOpen_empty,Or.inl rfl,by simp⟩
  obtain ⟨I,rfl,hI⟩ := h.resolve_left hs.ne_empty
  let l := fun i => sInf (I i)
  let u := fun i => sSup (I i)
  have inner : rect l u ⊆ univ.pi I := by
    intro x hx i _
    have ne : (I i).Nonempty := ⟨hs.choose i,hs.choose_spec i trivial⟩
    obtain ⟨y,hy,ly⟩ := exists_lt_of_csInf_lt ne (hx i trivial).1
    obtain ⟨z,hz,uz⟩ := exists_lt_of_lt_csSup ne (hx i trivial).2
    exact (hI i).1.out hy hz ⟨ly.le,uz.le⟩
  have out : univ.pi I ⊆ Icc l u := fun x hx =>
    ⟨fun i => csInf_le (hI i).2.1 (hx i trivial),fun i => le_csSup (hI i).2.2 (hx i trivial)⟩
  let v (r : ℝ) := ∏ i, ENNReal.ofReal ((u i + r) - (l i - r))
  have eq : volume (univ.pi I) = v 0 := by
    apply le_antisymm
    · simpa [Real.volume_Icc_pi,v] using measure_mono (μ := volume) out
    · simpa [rect,Real.volume_pi_Ioo,v] using measure_mono (μ := volume) inner
  have cont : Continuous v := by
    unfold v
    have c := ENNReal.continuous_coe.comp (continuous_finsetProd Finset.univ
      (f := fun i r => Real.toNNReal ((u i + r) - (l i - r))) (by intros; fun_prop))
    simpa [Function.comp_def,ENNReal.ofNNReal_finsetProd,ENNReal.ofReal] using c
  have fin : v 0 ≠ ∞ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, v r < v 0 + ε :=
    cont.continuousWithinAt.eventually (gt_mem_nhds (ENNReal.lt_add_right fin he.ne'))
  obtain ⟨r,high,hr⟩ := (ev.and self_mem_nhdsWithin).exists
  change 0 < r at hr
  refine ⟨rect (fun i => l i - r) (fun i => u i + r),?_,
    isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo),
    Or.inr ⟨_,rfl,fun _ => ⟨ordConnected_Ioo,bddBelow_Ioo,bddAbove_Ioo⟩⟩,?_⟩
  · intro x hx i _
    exact ⟨(sub_lt_self _ hr).trans_le ((out hx).1 i),((out hx).2 i).trans_lt (lt_add_of_pos_right _ hr)⟩
  · rw [eq,rect,Real.volume_pi_Ioo]; exact high.le

private lemma approx (A : Set V) (fin : outer A ≠ ∞) (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ O, A ⊆ O ∧ IsOpen O ∧ outer O < outer A + ε := by
  have cheap := ENNReal.lt_add_right fin he.ne'
  conv_lhs at cheap => rw [covers]
  simp only [iInf_lt_iff,exists_prop] at cheap
  obtain ⟨t,ht,sub,cost⟩ := cheap
  obtain ⟨δ,pos,small⟩ := ENNReal.exists_pos_sum_of_countable' (tsub_pos_iff_lt.mpr cost).ne' ℕ
  rw [lt_tsub_iff_right,add_comm] at small
  choose U incl op box bound using fun i => enlarge (ht i) (pos i)
  refine ⟨⋃ i, U i,sub.trans (iUnion_mono incl),isOpen_iUnion op,?_⟩
  rw [covers]
  refine lt_of_le_of_lt (iInf_le_of_le U (iInf_le_of_le box (iInf_le _ Subset.rfl))) ?_
  exact lt_of_le_of_lt (tsum_le_tsum bound) (by rwa [tsum_add])

theorem certificate (A : Set V) :
    (outer.IsCaratheodory A ↔ Outside outer A) ∧
    (outer.IsCaratheodory A ↔ Inside outer A) ∧
    (outer.IsCaratheodory A ↔ Sandwich outer A) := by
  have fin (k : ℕ) : outer (closedBall (0 : V) k) ≠ ∞ := by
    rw [closedBall_pi _ (by positivity), existence.2.1 _ (by
      intro i
      rw [Real.closedBall_eq_Icc]
      exact ⟨ordConnected_Icc,bddBelow_Icc,bddAbove_Icc⟩)]
    exact ENNReal.prod_ne_top fun _ _ => (isCompact_closedBall _ _).measure_lt_top.ne
  exact regularity outer existence.2.2.1 (fun k => closedBall 0 (k : ℝ))
    (fun _ => measurableSet_closedBall) fin (iUnion_closedBall_nat _) approx A
end
end Arche.Lessons.Astra.AnaLengthAnalysis1.OpenOutside
