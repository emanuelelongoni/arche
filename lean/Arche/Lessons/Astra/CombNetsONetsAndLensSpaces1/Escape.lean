import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Seven

/-! The eight possibilities for the two ends of the extra ear up to symmetry.
In the two obstructed configurations we change hubs as in Wilson’s proof. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Escape

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Ways Seven
variable {V : Type*} {G : SimpleGraph V} {u v w : V}


variable {H : G.Subgraph} {x y a b₁ b₂ c₁ c₂ : V} {d : List V}

lemma hubs (f : Frame H x y a b₁ b₂ c₁ c₂) (e : Extra H x y d) :
    GoodTheta G := by
  by_cases len : d.length = 2
  · refine ⟨x,y,[b₁,b₂],[c₁,c₂],d,⟨?_,?_,?_,?_,?_⟩,?_⟩
    · exact step.mpr ⟨f.xb.adj_sub,step.mpr ⟨f.bb.adj_sub,edge.mpr f.by'.adj_sub⟩⟩
    · exact step.mpr ⟨f.xc.adj_sub,step.mpr ⟨f.cc.adj_sub,edge.mpr f.cy.adj_sub⟩⟩
    · exact e.way
    · have n := f.nd
      have sep := e.fresh
      have dd := e.nd
      simp [f.vs] at sep
      simp at n ⊢
      grind
    · simp only [Lengths,List.length_cons,List.length_nil]; omega
    · simp only [Bad,List.length_cons,List.length_nil]; omega
  · refine ⟨x,y,[a],[b₁,b₂],d,⟨?_,?_,?_,?_,?_⟩,?_⟩
    · exact step.mpr ⟨f.xa.adj_sub,edge.mpr f.ay.adj_sub⟩
    · exact step.mpr ⟨f.xb.adj_sub,step.mpr ⟨f.bb.adj_sub,edge.mpr f.by'.adj_sub⟩⟩
    · exact e.way
    · have n := f.nd
      have sep := e.fresh
      have dd := e.nd
      simp [f.vs] at sep
      simp at n ⊢
      grind
    · simp only [Lengths,List.length_cons,List.length_nil]; omega
    · simp only [Bad,List.length_cons,List.length_nil]; omega

lemma shortEnd (f : Frame H x y a b₁ b₂ c₁ c₂) (e : Extra H x a d) :
    GoodTheta G := by
  have := e.long f.xa
  refine ⟨x,a,[],[b₁,b₂,y],d,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact edge.mpr f.xa.adj_sub
  · exact step.mpr ⟨f.xb.adj_sub,step.mpr ⟨f.bb.adj_sub,step.mpr ⟨f.by'.adj_sub,edge.mpr f.ay.symm.adj_sub⟩⟩⟩
  · exact e.way
  · have n := f.nd
    have sep := e.fresh
    have dd := e.nd
    simp [f.vs] at sep
    simp at n ⊢
    grind
  · simp only [Lengths,List.length_cons,List.length_nil]; omega
  · simp only [Bad,List.length_cons,List.length_nil]; omega

lemma longEnd (f : Frame H x y a b₁ b₂ c₁ c₂) (e : Extra H x b₁ d) :
    GoodTheta G := by
  have := e.long f.xb
  refine ⟨x,b₁,[],[a,y,b₂],d,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact edge.mpr f.xb.adj_sub
  · exact step.mpr ⟨f.xa.adj_sub,step.mpr ⟨f.ay.adj_sub,step.mpr ⟨f.by'.symm.adj_sub,edge.mpr f.bb.symm.adj_sub⟩⟩⟩
  · exact e.way
  · have n := f.nd
    have sep := e.fresh
    have dd := e.nd
    simp [f.vs] at sep
    simp at n ⊢
    grind
  · simp only [Lengths,List.length_cons,List.length_nil]; omega
  · simp only [Bad,List.length_cons,List.length_nil]; omega

lemma distanceTwo (f : Frame H x y a b₁ b₂ c₁ c₂) (e : Extra H x b₂ d) :
    GoodTheta G := by
  refine ⟨x,b₂,[b₁],[c₁,c₂,y],d,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact step.mpr ⟨f.xb.adj_sub,edge.mpr f.bb.adj_sub⟩
  · exact step.mpr ⟨f.xc.adj_sub,step.mpr ⟨f.cc.adj_sub,step.mpr ⟨f.cy.adj_sub,edge.mpr f.by'.symm.adj_sub⟩⟩⟩
  · exact e.way
  · have n := f.nd
    have sep := e.fresh
    have dd := e.nd
    simp [f.vs] at sep
    simp at n ⊢
    grind
  · simp only [Lengths,List.length_cons,List.length_nil]; omega
  · simp only [Bad,List.length_cons,List.length_nil]; omega

lemma shortLong (f : Frame H x y a b₁ b₂ c₁ c₂) (e : Extra H a b₁ d) :
    GoodTheta G := by
  refine ⟨a,x,[],[y,c₂,c₁],(d ++ [b₁]),⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact edge.mpr f.xa.symm.adj_sub
  · exact step.mpr ⟨f.ay.adj_sub,step.mpr ⟨f.cy.symm.adj_sub,step.mpr ⟨f.cc.symm.adj_sub,edge.mpr f.xc.symm.adj_sub⟩⟩⟩
  · exact Ways.join e.way (edge.mpr f.xb.symm.adj_sub)
  · have n := f.nd
    have sep := e.fresh
    have dd := e.nd
    simp [f.vs] at sep
    simp [List.nodup_append] at n ⊢
    grind
  · simp only [Lengths,List.length_cons,List.length_nil,List.length_append]; omega
  · simp only [Bad,List.length_cons,List.length_nil,List.length_append]; omega

lemma middle (f : Frame H x y a b₁ b₂ c₁ c₂) (e : Extra H b₁ b₂ d) :
    GoodTheta G := by
  have := e.long f.bb
  refine ⟨b₁,b₂,[],[x,a,y],d,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact edge.mpr f.bb.adj_sub
  · exact step.mpr ⟨f.xb.symm.adj_sub,step.mpr ⟨f.xa.adj_sub,step.mpr ⟨f.ay.adj_sub,edge.mpr f.by'.symm.adj_sub⟩⟩⟩
  · exact e.way
  · have n := f.nd
    have sep := e.fresh
    have dd := e.nd
    simp [f.vs] at sep
    simp at n ⊢
    grind
  · simp only [Lengths,List.length_cons,List.length_nil]; omega
  · simp only [Bad,List.length_cons,List.length_nil]; omega

lemma sameEnd (f : Frame H x y a b₁ b₂ c₁ c₂) (e : Extra H b₁ c₁ d) :
    GoodTheta G := by
  refine ⟨b₁,c₁,[x],[b₂,y,c₂],d,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact step.mpr ⟨f.xb.symm.adj_sub,edge.mpr f.xc.adj_sub⟩
  · exact step.mpr ⟨f.bb.adj_sub,step.mpr ⟨f.by'.adj_sub,step.mpr ⟨f.cy.symm.adj_sub,edge.mpr f.cc.symm.adj_sub⟩⟩⟩
  · exact e.way
  · have n := f.nd
    have sep := e.fresh
    have dd := e.nd
    simp [f.vs] at sep
    simp at n ⊢
    grind
  · simp only [Lengths,List.length_cons,List.length_nil]; omega
  · simp only [Bad,List.length_cons,List.length_nil]; omega

lemma opposite (f : Frame H x y a b₁ b₂ c₁ c₂) (e : Extra H b₁ c₂ d) :
    GoodTheta G := by
  refine ⟨b₁,x,[],[b₂,y,a],(d ++ [c₂,c₁]),⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact edge.mpr f.xb.symm.adj_sub
  · exact step.mpr ⟨f.bb.adj_sub,step.mpr ⟨f.by'.adj_sub,step.mpr ⟨f.ay.symm.adj_sub,edge.mpr f.xa.symm.adj_sub⟩⟩⟩
  · exact Ways.join e.way (step.mpr ⟨f.cc.symm.adj_sub,edge.mpr f.xc.symm.adj_sub⟩)
  · have n := f.nd
    have sep := e.fresh
    have dd := e.nd
    simp [f.vs] at sep
    simp [List.nodup_append] at n ⊢
    grind
  · simp only [Lengths,List.length_cons,List.length_nil,List.length_append]; omega
  · simp only [Bad,List.length_cons,List.length_nil,List.length_append]; omega

lemma all_pairs (f : Frame H x y a b₁ b₂ c₁ c₂)
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (ne : u ≠ v) (e : Extra H u v d) : GoodTheta G := by
  simp [f.vs] at hu hv
  rcases hu with h|h|h|h|h|h|h <;> subst u <;>
    rcases hv with k|k|k|k|k|k|k <;> subst v
  · exact (ne rfl).elim
  · exact hubs f e
  · exact shortEnd f e
  · exact longEnd f e
  · exact distanceTwo f e
  · exact longEnd f.exchange e
  · exact distanceTwo f.exchange e
  · exact hubs f e.rev
  · exact (ne rfl).elim
  · exact shortEnd f.across e
  · exact distanceTwo f.across e
  · exact longEnd f.across e
  · exact distanceTwo f.across.exchange e
  · exact longEnd f.across.exchange e
  · exact shortEnd f e.rev
  · exact shortEnd f.across e.rev
  · exact (ne rfl).elim
  · exact shortLong f e
  · exact shortLong f.across e
  · exact shortLong f.exchange e
  · exact shortLong f.across.exchange e
  · exact longEnd f e.rev
  · exact distanceTwo f.across e.rev
  · exact shortLong f e.rev
  · exact (ne rfl).elim
  · exact middle f e
  · exact sameEnd f e
  · exact opposite f e
  · exact distanceTwo f e.rev
  · exact longEnd f.across e.rev
  · exact shortLong f.across e.rev
  · exact middle f e.rev
  · exact (ne rfl).elim
  · exact opposite f.across e
  · exact sameEnd f.across e
  · exact longEnd f.exchange e.rev
  · exact distanceTwo f.across.exchange e.rev
  · exact shortLong f.exchange e.rev
  · exact sameEnd f e.rev
  · exact opposite f.across e.rev
  · exact (ne rfl).elim
  · exact middle f.exchange e
  · exact distanceTwo f.exchange e.rev
  · exact longEnd f.across.exchange e.rev
  · exact shortLong f.across.exchange e.rev
  · exact opposite f e.rev
  · exact sameEnd f.across e.rev
  · exact middle f.exchange e.rev
  · exact (ne rfl).elim

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Escape
