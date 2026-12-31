import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Splice
import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Turn
import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Board

/-! Wilson’s three-path lemma for a direct edge or a trip long enough for a disjoint translate. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.LongPaths

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Blocks Board FirstEar Splice Turn
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable {a b c : List V} {x y : V}

omit [DecidableEq V] in
lemma two_head (l : List V) (h : 2 ≤ l.length) : ∃ z t s, l = z :: t :: s := by
  cases l with
  | nil => simp at h
  | cons z l =>
    cases l with
    | nil => simp at h
    | cons t s => exact ⟨z,t,s,rfl⟩

omit [DecidableEq V] in
lemma one_head (l : List V) (h : 1 ≤ l.length) : ∃ z s, l = z :: s := by
  cases l with
  | nil => simp at h
  | cons z s => exact ⟨z,s,rfl⟩

lemma turn_or_edge (h : Routes G x y a b c) (hb : 1 ≤ b.length) (hc : 1 ≤ c.length)
    (room : a = [] ∨ ∃ j, Shift (b.length + c.length + 1) (b.length + 1) j) :
    HasThree (loops G x) (board y a b c) := by
  obtain ⟨i,k,s,eqs⟩ := two_head (b ++ [y]) (by simp; omega)
  obtain ⟨z,t,eqt⟩ := one_head c.reverse (by simpa)
  have p := available (swapAB h)
  have q := available (rotate_routes h)
  let l := (i :: k :: s) ++ (z :: t)
  have dl : (b ++ [y] ++ a.reverse ++ c.reverse).Nodup := by
    have nd := h.distinct
    simp [List.nodup_append] at nd ⊢
    grind
  have eq : trip y b c = l := by simp only [trip,eqs,eqt,l]
  have nd : l.Nodup := eq ▸ trip_nd (rotate_routes h).distinct
  have len : l.length = b.length + c.length + 1 := by rw [← eq]; simp [trip]; omega
  have sub (w) (hw : w ∈ l) : w ∈ board y a b c := by
    rw [← eq,mem_trip] at hw
    simp [board]
    tauto
  rw [eq] at q
  rw [trip,eqs] at p
  rw [eqs,eqt] at dl
  by_cases e : a = []
  · rw [e,List.reverse_nil,List.append_nil] at p
    have m := direct nd p q
    have d := nd
    simp [l] at d
    exact ⟨i,sub i (by simp [l]),z,sub z (by simp [l]),k,sub k (by simp [l]),
      by grind, by grind, by grind,m⟩
  obtain ⟨j,hj⟩ := room.resolve_left e
  obtain ⟨w,r,eqr⟩ := one_head a.reverse (by simp; exact List.length_pos_of_ne_nil e)
  rw [eqr] at p dl
  have m := commutator dl p q
  have gap : b.length + 1 < l.length := by omega
  have wz : l[b.length + 1] = z := by
    have nk : (i :: k :: s).length = b.length + 1 := by rw [← eqs]; simp
    dsimp only [l]
    rw [List.getElem_append_right nk.le]
    simp [nk]
  have fresh : w ∉ l := by
    simp [List.nodup_append,l] at dl ⊢
    grind
  have mem : w ∈ board y a b c := by
    have mw : w ∈ a.reverse := by simp [eqr]
    exact .inr (.inl (List.mem_reverse.mp mw))
  apply on_cycle nd (j := j) (by rwa [len]) (by omega) (by omega) gap fresh mem sub q
  rw [wz]
  exact m

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.LongPaths
