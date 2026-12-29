import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Stir

/-! An ear can be added to any proper subgraph with two vertices. Grow the starting
subgraph by ears until it is the entire graph. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Grow

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Stir
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable [Finite V]

omit [DecidableEq V] [Finite V] in
/-- The extension argument of GraphMinors.Ears.step3, beginning with an arbitrary H. -/
lemma noear_top (h : TwoConnected G) {H : G.Subgraph} (size : 1 < H.verts.ncard)
    (none : ∀ {u v : V} (q : G.Walk u v), IsEar H q → False) : H = ⊤ := by
  have hedge : ∀ x ∈ H.verts, ∀ y ∈ H.verts, G.Adj x y → H.Adj x y := by
    intro x hx y hy hxy
    by_contra hn
    exact none hxy.toWalk ⟨.of_adj hxy, hxy.ne, hx, hy, by simp, by simpa using hn⟩
  have verts : ∀ z, z ∈ H.verts := by
    intro z
    by_contra hz
    obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero (show H.verts.ncard ≠ 0 by omega)
    obtain ⟨p⟩ := h.2.1.preconnected y z
    obtain ⟨⟨⟨v,w⟩,hvw⟩, -, hv, hw⟩ := p.exists_boundary_dart H.verts hy hz
    simp only at hv hw hvw
    obtain ⟨t,ht,ne⟩ := Set.exists_ne_of_one_lt_ncard size v
    obtain ⟨p,hp,hpv⟩ := ((connected_iff.mp (h.2.2 v)).2 w hvw.ne' t ne).path
    obtain ⟨u,hu,q,hq,hs,-,first⟩ := first_meet p hp ht
    have away : v ∉ q.support := fun hm => hpv v (hs hm) rfl
    refine none (Walk.cons hvw q) ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hq,away⟩,
      fun e => away (e ▸ q.end_mem_support), hv, hu, ?_, ?_⟩
    · intro x hx nx nu hxH
      rcases List.mem_cons.mp (by simpa using hx) with rfl | hx
      · exact nx rfl
      · exact nu (first x hx hxH)
    · intro e he heH
      rcases List.mem_cons.mp (by simpa using he) with rfl | he
      · exact hw (H.edge_vert (Subgraph.mem_edgeSet.mp heH).symm)
      · induction e with | _ x y =>
        have xy := Subgraph.mem_edgeSet.mp heH
        have ex := first x (q.fst_mem_support_of_mem_edges he) (H.edge_vert xy)
        have ey := first y (q.snd_mem_support_of_mem_edges he) (H.edge_vert xy.symm)
        exact xy.ne (ex.trans ey.symm)
  ext x y
  · simp [verts]
  · exact ⟨fun e => e.adj_sub,fun e => hedge x (verts x) y (verts y) e⟩

omit [DecidableEq V] [Finite V] in
lemma add_ear (h : TwoConnected G) {H : G.Subgraph} (size : 1 < H.verts.ncard) (ne : H ≠ ⊤) :
    ∃ (u v : V) (q : G.Walk u v), IsEar H q := by
  by_contra! no
  exact ne (noear_top h size fun q hq => no _ _ q hq)

lemma grow (h : TwoConnected G) (start : ∃ H : G.Subgraph, Rich H) : Rich (⊤ : G.Subgraph) := by
  obtain ⟨H,hH,max⟩ := exists_max Rich (fun H : G.Subgraph => H.edgeSet.ncard) G.edgeSet.ncard
    (fun H _ => Set.ncard_le_ncard H.edgeSet_subset (Set.toFinite _)) start
  have top : H = ⊤ := by
    apply noear_top h (show 1 < H.verts.ncard by have := hH.2.1; omega)
    intro u v q hq
    refine (max _ (ear_rich hH hq)).not_gt (Set.ncard_lt_ncard ?_ (Set.toFinite _))
    rw [Subgraph.edgeSet_sup, Walk.edgeSet_toSubgraph]
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left,fun he => ?_⟩
    cases q with
    | nil => exact hq.ne rfl
    | cons k p =>
      have hm : ∀ e ∈ (Walk.cons k p).edges, e ∈ H.edgeSet := fun e h => he ▸ Or.inr h
      exact hq.edges _ List.mem_cons_self (hm _ List.mem_cons_self)
  exact top ▸ hH

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Grow
