import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.FirstEar

/-! The puzzle on three internally disjoint paths. Each trip around two paths gives
a cycle on the places of both paths, including the far hub. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Board

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Blocks Ways FirstEar Puzzle
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable {a b c : List V} {x y : V}

def board (y : V) (a b c : List V) : Set V :=
  {z | z = y ∨ z ∈ a ∨ z ∈ b ∨ z ∈ c}

def trip (y : V) (a b : List V) := a ++ [y] ++ b.reverse

omit [DecidableEq V] in
@[simp] lemma mem_trip {t : V} : t ∈ trip y a b ↔ t = y ∨ t ∈ a ∨ t ∈ b := by
  simp [trip]; tauto

omit [DecidableEq V] in
lemma trip_nd (d : (x :: y :: (a ++ b ++ c)).Nodup) : (trip y a b).Nodup := by
  simp [trip,List.nodup_append] at d ⊢
  grind

lemma available (h : Routes G x y a b c) : (trip y a b).formPerm ∈ loops G x := by
  apply pair_mem h.first h.second
  have d := h.distinct
  simp [List.nodup_append] at d ⊢
  grind

lemma action (h : Routes G x y a b c) :
    Acts (loops G x) (board y a b c) (trip y a b).formPerm := by
  apply acts_round (available h)
  simp [board]
  tauto

omit [DecidableEq V] in
lemma rotate_board : board y b c a = board y a b c := by
  ext; simp [board]; tauto

omit [DecidableEq V] in
lemma rotate_routes (h : Routes G x y a b c) : Routes G x y b c a := swapBC (swapAB h)

lemma part_two {K : Set V} (h : Routes G x y a b c)
    (part : Part (loops G x) (board y a b c) K) (hy : y ∈ K) {z : V}
    (hz : z ∈ c) (hzK : z ∈ K) : ∀ t ∈ trip y a b, t ∈ K := by
  have d := h.distinct
  have off : z ∉ trip y a b := by
    simp [List.nodup_append] at d ⊢
    grind
  exact part_cover part (action h) (trip_nd d) hzK
    (by rwa [List.formPerm_apply_of_notMem off]) hy (by simp)

lemma part_all {K : Set V} (h : Routes G x y a b c)
    (part : Part (loops G x) (board y a b c) K) (hy : y ∈ K) {z : V}
    (hz : z ∈ c) (hzK : z ∈ K) : board y a b c ⊆ K := by
  have ab := part_two h part hy hz hzK
  have hc : ∀ t ∈ c, t ∈ K := by
    by_cases ha : a = []
    · have hp := h.lengths.1
      rw [ha,List.length_nil,zero_add] at hp
      obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hp)
      have p : Part (loops G x) (board y c a b) K := by
        rwa [rotate_board (b := c) (c := a) (a := b),rotate_board]
      have ca := part_two (rotate_routes (rotate_routes h)) p hy hw (ab w (by simp [hw]))
      exact fun t ht => ca t (by simp [ht])
    · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ ha
      have p : Part (loops G x) (board y b c a) K := by rwa [rotate_board]
      have bc := part_two (rotate_routes h) p hy hw (ab w (by simp [hw]))
      exact fun t ht => bc t (by simp [ht])
  rintro t (rfl | ht | ht | ht)
  · exact hy
  · exact ab t (by simp [ht])
  · exact ab t (by simp [ht])
  · exact hc t ht

lemma primitive [Finite V] (h : Routes G x y a b c)
    (short : HasThree (loops G x) (board y a b c)) :
    Threes (loops G x) (board y a b c) := by
  refine jordan_on (a := y) (by simp [board]) ⟨_,action h,?_⟩ ?_ short
  · apply (List.formPerm_apply_mem_ne_self_iff _ (trip_nd h.distinct) y (by simp)).mpr
    have := h.lengths.1
    simp [trip]
    omega
  · intro K part hy z hz hzK ne
    rcases hz with e|ha|hb|hc
    · contradiction
    · rw [← rotate_board] at part ⊢
      exact part_all (rotate_routes h) part hy ha hzK
    · rw [← rotate_board, ← rotate_board] at part ⊢
      exact part_all (rotate_routes (rotate_routes h)) part hy hb hzK
    · exact part_all h part hy hc hzK

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Board
