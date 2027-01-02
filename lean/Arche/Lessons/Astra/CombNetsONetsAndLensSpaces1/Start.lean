import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Escape

/-! Wilson’s first step. Choose a nonexceptional three-path subgraph. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Start

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared FirstEar Grow Seven Escape
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable [Finite V]

omit [DecidableEq V] in
lemma avoid (h : TwoConnected G) (ne : ¬Exceptional G)
    {x y a b₁ b₂ c₁ c₂ : V} (t : Routes G x y [a] [b₁,b₂] [c₁,c₂]) : GoodTheta G := by
  obtain ⟨p,hp⟩ := t.first
  obtain ⟨q,hq⟩ := t.second
  obtain ⟨r,hr⟩ := t.third
  let H := p.toSubgraph ⊔ q.toSubgraph ⊔ r.toSubgraph
  have n : [x,y,a,b₁,b₂,c₁,c₂].Nodup := t.distinct
  have nt : H ≠ ⊤ := fun e => ne ⟨x,y,a,b₁,b₂,c₁,c₂,p,q,r,n,hp,hq,hr,e⟩
  have f : Frame H x y a b₁ b₂ c₁ c₂ := label p q r n hp hq hr
  have size : 1 < H.verts.ncard := by
    have le : ({x,y} : Set V) ⊆ H.verts := by
      intro z hz
      simp [f.vs]
      simp at hz
      tauto
    have xy : x ≠ y := by simp at n; tauto
    have := Set.ncard_le_ncard le (Set.toFinite _)
    rwa [Set.ncard_pair xy] at this
  obtain ⟨u,v,s,ear⟩ := add_ear h size nt
  obtain ⟨d,e⟩ := extra ear
  exact all_pairs f ear.left ear.right ear.ne e

lemma start (h : TwoConnected G) (nc : ¬ CycleGraph G) (ne : ¬ Exceptional G) :
    GoodTheta G := by
  obtain ⟨x,y,a,b,c,r⟩ := FirstEar.first h nc
  by_cases bad : Bad a.length b.length c.length
  · have ordered : ∃ i j k, Routes G x y i j k ∧ i.length = 1 ∧ j.length = 2 ∧ k.length = 2 := by
      rcases bad with t|t|t
      · exact ⟨a,b,c,r,t⟩
      · exact ⟨b,a,c,swapAB r,t⟩
      · exact ⟨c,a,b,swapAB (swapBC r),t⟩
    obtain ⟨i,j,k,ways,hi,hj,hk⟩ := ordered
    obtain ⟨s,t,rfl⟩ := List.length_eq_two.mp hj
    obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp hk
    rw [List.eq_cons_of_length_one hi] at ways
    exact avoid h ne ways
  · exact ⟨x,y,a,b,c,r,bad⟩

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Start
