import Arche.Lessons.GraphMinors.Shared

/-! Auxiliary lemmas on graphs without cycles, for the certificates of comb-wqo. -/

open SimpleGraph Relation
namespace Arche.Lessons.CombWqo
open GraphMinors
universe u
variable {V : Type u} {G : SimpleGraph V}

lemma Link.trans' {S : Set V} {a b c : V} (h : Link G S a b) (k : Link G S b c) : Link G S a c :=
  ReflTransGen.trans h k

/-- In a graph without cycles the ends of an edge are not joined without this edge. -/
lemma no_way_around (ac : G.IsAcyclic) {x y : V} (e : G.Adj x y)
    (h : Link (G.deleteEdges {s(x, y)}) Set.univ x y) : False := by
  have b := isAcyclic_iff_forall_adj_isBridge.1 ac e
  rw [isBridge_iff] at b
  refine b ?_
  rw [reachable_iff_reflTransGen]
  exact ReflTransGen.mono (fun _ _ s => s.1) _ _ h

/-- In a graph without cycles two different neighbours of `r` are not joined outside of `r`. -/
lemma unique_neighbour (ac : G.IsAcyclic) {r c c' : V} (h : G.Adj r c) (h' : G.Adj r c')
    (l : Link G {r}ᶜ c c') : c = c' := by
  by_contra ne
  refine no_way_around ac h ?_
  refine .head (b := c') ⟨?_, trivial, trivial⟩ ((l.mono ?_ (Set.subset_univ _)).symm)
  · rw [deleteEdges_adj]
    refine ⟨h', fun q => ne ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at q
    rcases q with q | q
    · exact q.2.symm
    · exact q.2.trans q.1 |>.symm
  · intro a ha b hb e
    rw [deleteEdges_adj]
    refine ⟨e, fun q => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at q
    rcases q with q | q
    · exact ha q.1
    · exact hb q.2

end Arche.Lessons.CombWqo
