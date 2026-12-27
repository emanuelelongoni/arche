import Arche.Lessons.Astra.SeriesCompositionSeries1.Shared
namespace Arche.Lessons.Astra.SeriesCompositionSeries1.Splicing
open Arche.Lessons.Astra.SeriesCompositionSeries1.Shared
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries
universe u
variable {G : Type u} [Group G]

lemma chain [Finite G] (S : Series G) (h : S.IsSubnormal) :
    ∃ T : Series G, T.IsComposition ∧ ∀ i : ℕ, ∃ k : ℕ, tm S i = tm T k := by
  induction e : S.length generalizing G with
  | zero =>
    obtain ⟨T,ht⟩ := exists_composition_by_descent G
    exact ⟨T,ht,fun i => ⟨T.length,by rw [tm_of_le S (by omega),tm_length]⟩⟩
  | succ n ih =>
    let N := tm S 1
    have : N.Normal := by
      have f := isSubnormal_iff.mp h 0 (by omega)
      rw [tm_zero] at f
      exact ⟨fun x hx g => f.conj_mem ⟨x,trivial⟩ hx ⟨g,trivial⟩⟩
    obtain ⟨Q,hq⟩ := exists_composition_by_descent (G ⧸ N)
    obtain ⟨T,ht,keep⟩ := ih (tail S) (tail_isSubnormal h) (by
      change S.length - 1 = n
      omega)
    have cg : (splice Q T).IsComposition :=
      splice_factorsHave (P := fun H _ => IsSimpleGroup H) isSimpleGroup_invariant hq ht
    refine ⟨splice Q T,cg,?_⟩
    rintro (_ | i)
    · exact ⟨0,by simp⟩
    obtain ⟨k,hk⟩ := keep i
    refine ⟨Q.length+k,?_⟩
    rw [tm_splice_right,← hk,tm_tail,Subgroup.map_subgroupOf_eq_of_le (tm_antitone S
      (show 1 ≤ i+1 by omega))]

theorem certificate (G : Type u) [Group G] [Finite G] : Claim G := by
  apply complete
  intro S h hs
  obtain ⟨T,ht,keep⟩ := chain S h
  refine ⟨T,ht,refines_of_strict hs (strict_of_isComposition ht) ?_⟩
  intro i
  obtain ⟨k,e⟩ := keep i
  exact ⟨⟨min k T.length,by omega⟩,(tm_val S i).symm.trans e⟩

end Arche.Lessons.Astra.SeriesCompositionSeries1.Splicing
