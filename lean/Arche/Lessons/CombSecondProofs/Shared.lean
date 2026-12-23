import Arche.Lessons.Matchings.Konig

/-! The comparison of covers and independent edges, a step of both second proofs of König's
theorem. -/

namespace Arche.Lessons.CombSecondProofs.Shared
open Finset
open Arche.Lessons.Matchings.Konig (Edges Match Cover Extrema)
variable {A B : Type} {E : A → B → Prop} {M : Edges A B} {L : Finset A} {R : Finset B}

/-- A cover contains an end of each of the independent edges, and these ends are different. -/
lemma cover_large (m : Match E M) (c : Cover E L R) : M.card ≤ L.card + R.card := by
  classical
  rw [← card_disjSum]
  let end' (p : A × B) : A ⊕ B := if p.1 ∈ L then .inl p.1 else .inr p.2
  refine card_le_card_of_injOn end' (fun p h => ?_) (fun p h q i e => ?_)
  · dsimp only [end']
    split_ifs with j
    · exact inl_mem_disjSum.mpr j
    · exact inr_mem_disjSum.mpr ((c _ _ (m.1 p h)).resolve_left j)
  · dsimp only [end'] at e
    split_ifs at e
    · exact m.2.1 h i (Sum.inl.inj e)
    · exact m.2.2 h i (Sum.inr.inj e)

/-- Independent edges and a cover that is not larger are both optimal. -/
lemma both_optimal (m : Match E M) (c : Cover E L R) (h : L.card + R.card ≤ M.card) :
    Extrema E :=
  ⟨M, L, R, m, c, le_antisymm (cover_large m c) h, fun _ n => (cover_large n c).trans h,
    fun _ _ d => h.trans (cover_large m d)⟩

end Arche.Lessons.CombSecondProofs.Shared
