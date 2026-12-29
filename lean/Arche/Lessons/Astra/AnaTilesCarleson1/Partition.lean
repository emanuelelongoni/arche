import Arche.Lessons.Astra.AnaTilesCarleson1.Nested

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Partition
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.Astra.AnaTilesCarleson1.Nested


variable {I J K : D} {x y : ℝ} {a b k : ℤ}
variable {T : Finset Tile} {s : Tile}

theorem narrow (g : Good T J) (h : I.box ⊆ J.box) : Good T I :=
  fun s p q => g s p (q.trans (triples h))

theorem avoids (g : Good T J) (p : s ∈ T) (h : x ∈ J.box) :
    J.len ≤ |x-s.I.mid| + s.I.len/2 := by
  obtain ⟨y,hy,f⟩ := Set.not_subset.mp (g s p)
  exact (far h f).trans ((abs_sub_le _ s.I.mid _).trans
    (add_le_add le_rfl (by rw [abs_sub_comm];exact near hy)))

theorem witness (g : J ∈ parts T) :
    ∃ u ∈ T, u.I.box ⊆ J.parent.triple := by
  by_contra! h
  exact g.2 h

theorem near_parent (g : J ∈ parts T) (h : x ∈ J.box) :
    ∃ u ∈ T, u.I.len ≤ 4*J.len ∧ |x-u.I.mid| ≤ 6*J.len := by
  obtain ⟨u,hu,f⟩ := witness g
  have a := (Ico_subset_Ico_iff (ends u.I)).mp f
  have b : u.I.len ≤ 6*J.len := by
    unfold D.hi at a
    linarith [parent_len J,a.1,a.2]
  have c := wide (in_triple _ (parent_mem J h)) (f (center _))
  rw [parent_len] at c
  refine ⟨u,hu,?_,by linarith⟩
  by_contra! q
  have d := twice (show J.parent.parent.len < u.I.len by
    rw [parent_len,parent_len];linarith)
  rw [parent_len,parent_len] at d
  linarith [pos J]

theorem meets (p : I ∈ parts T) (q : J ∈ parts T) (a : x ∈ I.box) (b : x ∈ J.box)
    (u : I.len < J.len) : False := by
  have v : I.parent.len ≤ J.len := by rw [parent_len];exact twice u
  exact p.2 (narrow q.1 (nest v (parent_mem I a) b))

theorem disjoint (T : Finset Tile) : (parts T).PairwiseDisjoint D.box := by
  intro I hI J hJ d
  change Disjoint I.box J.box
  by_contra v
  obtain ⟨x,a,b⟩ := Set.not_disjoint_iff.mp v
  rcases lt_trichotomy I.len J.len with u|u|u
  · exact meets hI hJ a b u
  · exact d (same u a b)
  · exact meets hJ hI b a u

theorem cover (h : T.Nonempty) : (⋃ J ∈ parts T, J.box) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨s,hs,min⟩ := T.exists_min_image (fun u => u.I.len) h
  let P (k : ℤ) := ∃ J : D, J.k = k ∧ x ∈ J.box ∧ Good T J
  have low : ∃ k, P k := by
    let J := D.atLevel (s.I.k-2) x
    have e : J.len = s.I.len / 4 := by
      change (2:ℝ)^(s.I.k-2) = (2:ℝ)^s.I.k/4
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)];norm_num
    refine ⟨_,J,rfl,level _ _,?_⟩
    intro u hu a
    have b := (Ico_subset_Ico_iff (ends u.I)).mp a
    unfold D.hi at b
    have z : s.I.len ≤ u.I.len := min u hu
    linarith [pos s.I,b.1,b.2]
  have upp : ∃ b, ∀ k, P k → k ≤ b := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (|x-s.I.mid|+s.I.len/2)
      (by norm_num : (1:ℝ) < 2)
    refine ⟨(i:ℤ),?_⟩
    rintro k ⟨J,rfl,hx,g⟩
    apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [zpow_natCast]
    exact (avoids g hs hx).trans hi.le
  obtain ⟨k,⟨J,hk,hx,g⟩,max⟩ := Int.exists_greatest_of_bdd upp low
  refine mem_iUnion₂.mpr ⟨J,⟨g,?_⟩,hx⟩
  intro hp
  have : J.k+1 ≤ k := max _ ⟨J.parent,rfl,parent_mem J hx,hp⟩
  omega
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Partition

