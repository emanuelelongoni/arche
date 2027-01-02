import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Board

/-! The subgraph of three paths is two-connected. Every two vertices lie on a common cycle. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.ThreePaths

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Board Ways FirstEar Puzzle
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable {a b c : List V} {x y : V}

omit [DecidableEq V] in
lemma pair_two (p q : G.Walk x y)
    (hp : p.support = x :: (a ++ [y])) (hq : q.support = x :: (b ++ [y]))
    (h : Routes G x y a b c) : Two (p.toSubgraph ⊔ q.toSubgraph) := by
  have d : (x :: y :: (a ++ b)).Nodup := by
    have nd := h.distinct
    simp [List.nodup_append] at nd ⊢
    grind
  have t := two_cycle (cycle_of_pair p q hp hq d h.lengths.1)
  rwa [Walk.toSubgraph_append,Walk.toSubgraph_reverse] at t

omit [DecidableEq V] in
lemma union_two {A B C : G.Subgraph} (ab : Two (A ⊔ B)) (ac : Two (A ⊔ C))
    (bc : Two (B ⊔ C)) (size : 4 ≤ (A ⊔ B ⊔ C).verts.ncard) : Two (A ⊔ B ⊔ C) := by
  refine ⟨le_trans (by decide : 3 ≤ 4) size,?_⟩
  intro W hW s hs ns t ht nt
  have lift : ∀ {K : G.Subgraph}, K ≤ A ⊔ B ⊔ C → Two K → s ∈ K.verts → t ∈ K.verts →
      Joined (A ⊔ B ⊔ C).Adj Wᶜ s t :=
    fun sub two ks kt => (two.2 W hW s ks ns t kt nt).mono (fun _ _ k => sub.2 k) subset_rfl
  have select : (s ∈ (A ⊔ B).verts ∧ t ∈ (A ⊔ B).verts) ∨
      (s ∈ (A ⊔ C).verts ∧ t ∈ (A ⊔ C).verts) ∨
      (s ∈ (B ⊔ C).verts ∧ t ∈ (B ⊔ C).verts) := by
    simp at hs ht ⊢
    grind
  rcases select with k | k | k
  · exact lift le_sup_left ab k.1 k.2
  · exact lift (sup_le_sup le_sup_left le_rfl) ac k.1 k.2
  · exact lift (sup_le_sup le_sup_right le_rfl) bc k.1 k.2

lemma rich_theta (h : Routes G x y a b c)
    (all : Threes (loops G x) (board y a b c)) : ∃ H : G.Subgraph, Rich H := by
  obtain ⟨p,hp⟩ := h.first
  obtain ⟨q,hq⟩ := h.second
  obtain ⟨r,hr⟩ := h.third
  let H := p.toSubgraph ⊔ q.toSubgraph ⊔ r.toSubgraph
  let l := x :: y :: (a ++ b ++ c)
  have vs : H.verts = (l.toFinset : Set V) := by
    ext z
    simp [H,l,hp,hq,hr]
    grind
  have size : 4 ≤ H.verts.ncard := by
    rw [vs,Set.ncard_coe_finset,List.toFinset_card_of_nodup h.distinct]
    obtain ⟨na,nb,nc⟩ := h.lengths
    simp only [List.length_cons,List.length_append]
    omega
  have ht := union_two (pair_two p q hp hq h) (pair_two p r hp hr (swapBC h))
    (pair_two q r hq hr (rotate_routes h)) size
  have board_eq : H.verts \ {x} = board y a b c := by
    have d := h.distinct
    ext z
    simp at d
    simp [vs,l,board]
    grind
  exact ⟨H,rich_of_one ht size (u := x) (by simp [vs,l])
    (by rwa [board_eq])⟩

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.ThreePaths
