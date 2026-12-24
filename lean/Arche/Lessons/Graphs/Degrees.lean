import Mathlib
open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Degrees
/-- x.comb.graphs.same-degree.solution - exclude one endpoint before pigeonholing. -/
theorem same {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) : ∃ x y, x ≠ y ∧ G.degree x = G.degree y := by
  classical
  let n := Fintype.card V
  have omitted : ∃ k ∈ range n, ∀ x, G.degree x ≠ k := by
    by_cases h : ∃ x, G.degree x = n - 1
    · obtain ⟨x,hx⟩ := h
      refine ⟨0, mem_range.mpr (by unfold n; omega), fun y => ?_⟩
      by_cases e : x = y
      · subst y; unfold n at hx; omega
      exact ((G.degree_pos_iff_exists_adj y).mpr
        ⟨x, ((G.degree_eq_card_sub_one x).mp hx e).symm⟩).ne'
    · exact ⟨n-1, mem_range.mpr (by unfold n; omega), not_exists.mp h⟩
  obtain ⟨k,hk,ho⟩ := omitted
  have small : #((range n).erase k) < #(univ : Finset V) := by
    rw [card_erase_of_mem hk, card_range, card_univ]; unfold n; omega
  obtain ⟨x,_,y,_,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small
    (fun x _ => mem_erase.mpr ⟨ho x, mem_range.mpr (G.degree_lt_card_verts x)⟩)
  exact ⟨x,y,hne,he⟩

abbrev C := cycleGraph 6
def T : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧ x.val / 3 = y.val / 3
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance : DecidableRel T.Adj := by unfold T; infer_instance

lemma halves (x y : Fin 6) : T.Reachable x y ↔ x.val / 3 = y.val / 3 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact h.2.trans ih
  · intro h
    rcases eq_or_ne x y with rfl | ne
    · exact .rfl
    exact (show T.Adj x y from ⟨ne,h⟩).reachable

/-- comb.graphs.false-degrees.witness - the hexagon and the two triples. -/
theorem witness :
    (∀ x, C.degree x = 2 ∧ T.degree x = 2) ∧ C.Connected ∧
    (∀ x y z, C.Adj x y → C.Adj y z → ¬ C.Adj x z) ∧
    (∀ x y, T.Reachable x y ↔ x.val / 3 = y.val / 3) ∧
    IsEmpty (C ≃g T) ∧
    T.edgeSet = (C.edgeSet \ {s(2,3),s(5,0)}) ∪ {s(2,0),s(3,5)} := by
  have hc : C.Connected := connected_cycleGraph_add_one
  refine ⟨?_,hc,?_,halves,?_,?_⟩
  · intro x
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    fin_cases x <;> decide
  · decide
  · refine ⟨fun e => ?_⟩
    have r := (hc (e.symm 0) (e.symm 3)).map e.toHom
    have h := (halves 0 3).mp (by simpa using r)
    revert h; decide
  · ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Set.mem_union,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,mem_edgeSet]
      revert x y
      decide
end Arche.Lessons.Graphs.Degrees
