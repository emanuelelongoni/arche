import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Grow

/-! Cut a starting cycle at the ends of the first ear. The three ways can be
named in any order. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.FirstEar

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Grow Ways
variable {V : Type*} {G : SimpleGraph V} {u v w : V}


variable {a b c : List V}

lemma single (p : G.Walk u v) (hp : p.support = [u,v]) : s(u,v) ∈ p.edges := by
  cases p with
  | nil => simp at hp
  | @cons _ w _ e p =>
    have : p.support = [v] := (List.cons.inj hp).2
    have eq : w = v := by
      have h := congrArg List.head? this
      cases p with
      | nil => rfl
      | cons _ _ => simpa using h
    rw [Walk.edges_cons]
    exact List.mem_cons.mpr (.inl (by rw [eq]))

lemma not_both_empty {H : G.Subgraph} {p q : G.Walk u v} (h : p.toSubgraph ≤ H)
    (ear : IsEar H q) (hp : p.support = u :: (a ++ [v]))
    (hq : q.support = u :: (b ++ [v])) : 0 < a.length + b.length := by
  by_contra! h0
  have ea : a = [] := List.length_eq_zero_iff.mp (by omega)
  have eb : b = [] := List.length_eq_zero_iff.mp (by omega)
  subst a b
  exact ear.edges _ (single q hq)
    (Subgraph.edgeSet_mono h ((Walk.mem_edges_toSubgraph p).mpr (single p hp)))

lemma three_ways (p q r : G.Walk u v) (cycle : (p.append q.reverse).IsCycle)
    (ear : IsEar (p.toSubgraph ⊔ q.toSubgraph) r)
    (hp : p.support = u :: (a ++ [v])) (hq : q.support = u :: (b ++ [v]))
    (hr : r.support = u :: (c ++ [v])) : Routes G u v a b c := by
  have round := around p q hp hq
  have d := cycle.support_nodup
  have d' := (Walk.isPath_def _).mp ear.path
  have clean (x) (hx : x ∈ c) : x ∉ a ∧ x ∉ b := by
    have hd := d'
    simp [hr,List.nodup_append] at hd
    have h := ear.inner x (by simp [hr,hx]) (by grind) (by grind)
    simp [hp,hq] at h
    tauto
  refine ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩,?_,?_,not_both_empty le_sup_left ear hp hr,
    not_both_empty le_sup_right ear hq hr⟩
  · simp [round,hr,List.nodup_append] at d d' ⊢
    grind
  · have := cycle.three_le_length
    have e := (p.append q.reverse).length_support
    rw [round] at e
    simp only [List.length_cons,List.length_append,List.length_reverse,List.length_nil] at e
    omega

lemma first [DecidableEq V] [Finite V] (h : TwoConnected G) (nc : ¬ CycleGraph G) :
    ∃ x y a b c, Routes G x y a b c := by
  obtain ⟨w,C,hC⟩ := Arche.Lessons.GraphMinors.Ears.step2 h
  have n := (two_cycle hC).1
  obtain ⟨x,y,r,ear⟩ := add_ear h (by omega : 1 < C.toSubgraph.verts.ncard)
    (fun e => nc ⟨w,C,hC,e⟩)
  have mx := (Walk.mem_verts_toSubgraph _).mp ear.left
  have my := (Walk.mem_verts_toSubgraph _).mp ear.right
  let D := C.rotate x mx
  have md : y ∈ D.support := (Walk.mem_support_rotate_iff _ _ _).mpr my
  let p := D.takeUntil y md
  let q := (D.dropUntil y md).reverse
  have cut : p.append q.reverse = D := by
    simp only [p,q,Walk.reverse_reverse]
    exact D.take_spec md
  have cycle : (p.append q.reverse).IsCycle := by rw [cut]; exact hC.rotate mx
  have union : p.toSubgraph ⊔ q.toSubgraph = C.toSubgraph := by
    rw [← Walk.toSubgraph_reverse q, ← Walk.toSubgraph_append,cut,Walk.toSubgraph_rotate]
  obtain ⟨a,ha⟩ := interior p ear.ne
  obtain ⟨b,hb⟩ := interior q ear.ne
  obtain ⟨c,hc⟩ := interior r ear.ne
  exact ⟨x,y,a,b,c,three_ways p q r cycle (by rwa [union]) ha hb hc⟩

lemma swapAB (h : Routes G u v a b c) : Routes G u v b a c := by
  have d := h.distinct
  have len := h.lengths
  refine ⟨h.second,h.first,h.third,?_,?_⟩
  · exact (List.Perm.cons _ (.cons _ (List.perm_append_comm.append_right c))).nodup_iff.mp d
  · unfold Lengths at *
    omega

lemma swapBC (h : Routes G u v a b c) : Routes G u v a c b := by
  have d := h.distinct
  have len := h.lengths
  refine ⟨h.first,h.third,h.second,?_,?_⟩
  · rw [List.append_assoc] at d ⊢
    exact (List.Perm.cons _ (.cons _ (List.perm_append_comm.append_left a))).nodup_iff.mp d
  · unfold Lengths at *
    omega

lemma sorted (h : Routes G u v a b c) (ok : ¬Bad a.length b.length c.length) :
    ∃ i j k, Routes G u v i j k ∧ i.length ≤ j.length ∧ j.length ≤ k.length ∧
      ¬ Bad i.length j.length k.length := by
  unfold Bad at ok
  rcases le_total a.length b.length with ab|ba
  · rcases le_total b.length c.length with bc|cb
    · exact ⟨a,b,c,h,ab,bc,ok⟩
    rcases le_total a.length c.length with ac|ca
    · exact ⟨a,c,b,swapBC h,ac,cb,by unfold Bad; omega⟩
    · exact ⟨c,a,b,swapAB (swapBC h),ca,ab,by unfold Bad; omega⟩
  · rcases le_total a.length c.length with ac|ca
    · exact ⟨b,a,c,swapAB h,ba,ac,by unfold Bad; omega⟩
    rcases le_total b.length c.length with bc|cb
    · exact ⟨b,c,a,swapBC (swapAB h),bc,ca,by unfold Bad; omega⟩
    · exact ⟨c,b,a,swapBC (swapAB (swapBC h)),cb,ba,by unfold Bad; omega⟩

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.FirstEar
