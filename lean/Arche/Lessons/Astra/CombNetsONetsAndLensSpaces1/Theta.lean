import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.LongPaths
import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Small
import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.ThreePaths

/-! A nonexceptional three-path graph supplies a three-cycle. Then use primitivity
and Jordan to start the ear argument. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Theta

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Board Blocks FirstEar LongPaths _root_.Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Small ThreePaths Turn
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable {a b c : List V} {x y : V}

lemma three (h : Routes G x y a b c) (ab : a.length ≤ b.length) (bc : b.length ≤ c.length)
    (ok : ¬ Bad a.length b.length c.length) : HasThree (loops G x) (board y a b c) := by
  have pos := h.lengths.1
  have hb : 1 ≤ b.length := by omega
  have hc : 1 ≤ c.length := by omega
  by_cases ea : a = []
  · exact turn_or_edge h hb hc (.inl ea)
  have ha := List.length_pos_of_ne_nil ea
  by_cases eb : b.length = 1
  · obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (by omega : a.length = 1)
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp eb
    exact two_short h
  by_cases long : 3 ≤ b.length
  · exact turn_or_edge h hb hc (.inr ⟨2,by unfold Shift; omega⟩)
  have lb : b.length = 2 := by omega
  by_cases lc : 5 ≤ c.length
  · exact turn_or_edge h hb hc (.inr ⟨4,by unfold Shift; omega⟩)
  by_cases la : a.length = 1
  · by_cases far : 4 ≤ c.length
    · have eq : board y a b c = board y b a c := by ext; simp [board]; tauto
      rw [eq]
      exact turn_or_edge (swapAB h) ha hc (.inr ⟨3,by unfold Shift; omega⟩)
    have len : c.length = 3 := by unfold Bad at ok; omega
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp la
    obtain ⟨j,k,rfl⟩ := List.length_eq_two.mp lb
    obtain ⟨s,t,w,rfl⟩ := List.length_eq_three.mp len
    exact short123 h
  have len : c.length = 2 ∨ c.length = 3 ∨ c.length = 4 := by omega
  obtain ⟨i,l,rfl⟩ := List.length_eq_two.mp (by omega : a.length = 2)
  obtain ⟨j,k,rfl⟩ := List.length_eq_two.mp lb
  rcases len with len|len|len
  · obtain ⟨s,t,rfl⟩ := List.length_eq_two.mp len
    exact short222 h
  · obtain ⟨s,t,w,rfl⟩ := List.length_eq_three.mp len
    exact short223 h
  · obtain ⟨s,t,w,z,rfl⟩ := List.length_eq_four.mp len
    exact short224 h

lemma theta [Finite V] (h : GoodTheta G) : ∃ H : G.Subgraph, Rich H := by
  obtain ⟨x,y,a,b,c,r,ok⟩ := h
  obtain ⟨i,j,k,r',ij,jk,ok'⟩ := sorted r ok
  exact rich_theta r' (Board.primitive r' (three r' ij jk ok'))

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Theta
