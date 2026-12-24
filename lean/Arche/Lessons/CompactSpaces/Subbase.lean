import Mathlib

open Set Filter Topology
namespace Arche.Lessons.CompactSpaces.Subbase
variable {X : Type*} [TopologicalSpace X]

private def SmallCover (M : Set (Set X)) :=
  ∃ Q ⊆ M, Q.Finite ∧ univ ⊆ ⋃₀ Q

private def Bad (M : Set (Set X)) :=
  (∀ U ∈ M, IsOpen U) ∧ univ ⊆ ⋃₀ M ∧ ¬ SmallCover M

private theorem enlarge {P : Set (Set X)} (hp : Bad P) :
    ∃ M, P ⊆ M ∧ Maximal Bad M := by
  apply zorn_subset_nonempty {M | Bad M} _ P hp
  intro c hc chain hn
  refine ⟨⋃₀ c, ?_, fun _ h => subset_sUnion_of_mem h⟩
  obtain ⟨A, ha⟩ := hn
  refine ⟨?_, (hc ha).2.1.trans (sUnion_mono (subset_sUnion_of_mem ha)), ?_⟩
  · rintro U ⟨B,hb,hu⟩
    exact (hc hb).1 U hu
  · rintro ⟨Q,hq,fq,cq⟩
    obtain ⟨B,hb,sub⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion
      ⟨A,ha⟩ chain.directedOn fq hq
    exact (hc hb).2.2 ⟨Q,sub,fq,cq⟩

/-- top.compact.subbase.proof. A maximal bad cover would already cover finitely. -/
theorem alexander (S : Set (Set X)) (op : ∀ U ∈ S, IsOpen U)
    (basis : ∀ U : Set X, IsOpen U → ∀ x ∈ U,
      ∃ B ⊆ S, B.Finite ∧ x ∈ ⋂₀ B ∧ ⋂₀ B ⊆ U)
    (test : ∀ P ⊆ S, univ ⊆ ⋃₀ P → SmallCover P) : CompactSpace X := by
  classical
  apply isCompact_univ_iff.mp
  apply isCompact_iff_finite_subcover.mpr
  intro I V hv cv
  have good : SmallCover (range V) := by
    by_contra no
    obtain ⟨M, _, hm⟩ := enlarge (P := range V)
      ⟨by rintro _ ⟨i,rfl⟩; exact hv i, by rwa [sUnion_range], no⟩
    have bad := hm.prop
    have miss : ¬ univ ⊆ ⋃₀ (M ∩ S) := by
      intro c
      obtain ⟨Q,hq,fq,cq⟩ := test _ inter_subset_right c
      exact bad.2.2 ⟨Q,hq.trans inter_subset_left,fq,cq⟩
    obtain ⟨x,_,hx⟩ := not_subset.mp miss
    obtain ⟨U,hu,hxu⟩ := bad.2.1 (mem_univ x)
    obtain ⟨B,hb,fb,xb,bu⟩ := basis U (bad.1 U hu) x hxu
    have extra (A : Set X) (ha : A ∈ B) :
        ∃ Q ⊆ M, Q.Finite ∧ ∀ y, y ∉ ⋃₀ Q → y ∈ A := by
      have out : A ∉ M := fun h => hx ⟨A,⟨h,hb ha⟩,mem_sInter.mp xb A ha⟩
      have sc : SmallCover (insert A M) := by
        by_contra n
        have bigger : Bad (insert A M) := by
          refine ⟨?_,bad.2.1.trans (sUnion_mono (subset_insert _ _)),n⟩
          rintro W (rfl | hw)
          · exact op _ (hb ha)
          · exact bad.1 _ hw
        exact out (hm.2 bigger (subset_insert _ _) (mem_insert _ _))
      obtain ⟨Q,hq,fq,cq⟩ := sc
      refine ⟨Q ∩ M, inter_subset_right, fq.inter_of_left _, ?_⟩
      intro y hy
      obtain ⟨W,hw,yw⟩ := cq (mem_univ y)
      rcases hq hw with e | w
      · exact e ▸ yw
      · exact (hy ⟨W,⟨hw,w⟩,yw⟩).elim
    choose! Q sub fin force using extra
    let R := ⋃ A, ⋃ _h : A ∈ B, Q A
    have fr : R.Finite := fb.biUnion fin
    apply bad.2.2
    refine ⟨insert U R, insert_subset hu (iUnion₂_subset sub), fr.insert _, fun y _ => ?_⟩
    by_cases h : y ∈ ⋃₀ R
    · exact sUnion_mono (subset_insert _ _) h
    refine ⟨U,mem_insert _ _,bu (mem_sInter.mpr fun A ha => force A ha y ?_)⟩
    exact fun hy => h (sUnion_mono (subset_iUnion₂ A ha) hy)
  obtain ⟨Q,hq,fq,cq⟩ := good
  choose i hi using fun q : Q => hq q.property
  let _ := fq.fintype
  refine ⟨Finset.univ.image i, fun y _ => ?_⟩
  obtain ⟨W,hw,yw⟩ := cq (mem_univ y)
  exact mem_iUnion₂.mpr ⟨i ⟨W,hw⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    by rw [hi]; exact yw⟩
end Arche.Lessons.CompactSpaces.Subbase
