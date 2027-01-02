import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Shared

/-! Walking out on one path and returning on another. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Ways

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable {a b c : List V}

omit [DecidableEq V] in
lemma interior (p : G.Walk u v) (ne : u ≠ v) : ∃ a : List V, p.support = u :: (a ++ [v]) := by
  cases p with
  | nil => exact False.elim (ne rfl)
  | cons h q =>
    refine ⟨q.support.dropLast, ?_⟩
    have h' := List.dropLast_append_getLast q.support_ne_nil
    rw [q.getLast_support] at h'
    rw [Walk.support_cons,h']

omit [DecidableEq V] in
lemma step {x : V} : Way G u v (x :: a) ↔ G.Adj u x ∧ Way G x v a := by
  constructor
  · rintro ⟨p,hp⟩
    cases p with
    | nil => simp at hp
    | @cons _ y _ e q =>
      have h : q.support = x :: (a ++ [v]) := List.cons.inj hp |>.2
      have hy : y = x := by
        have := congrArg List.head? h
        cases q <;> simpa using this
      subst y
      exact ⟨e,q,h⟩
  · rintro ⟨e,q,h⟩
    exact ⟨.cons e q, by simp [h]⟩

omit [DecidableEq V] in
lemma edge : Way G u v [] ↔ G.Adj u v := by
  constructor
  · rintro ⟨p,hp⟩
    cases p with
    | nil => simp at hp
    | @cons _ y _ e q =>
      have h : q.support = [v] := (List.cons.inj hp).2
      cases q with
      | nil => exact e
      | cons _ p => cases p <;> simp at h
  · intro h
    exact ⟨.cons h .nil,rfl⟩

omit [DecidableEq V] in
lemma flip (h : Way G u v a) : Way G v u a.reverse := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by simp [hp]⟩

omit [DecidableEq V] in
lemma join (h : Way G u v a) (k : Way G v w b) : Way G u w (a ++ v :: b) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p.append q,by simp [Walk.support_append,hp,hq]⟩

omit [DecidableEq V] in
lemma around (p : G.Walk u v) (q : G.Walk u v)
    (hp : p.support = u :: (a ++ [v])) (hq : q.support = u :: (b ++ [v])) :
    (p.append q.reverse).support = u :: ((a ++ [v] ++ b.reverse) ++ [u]) := by
  simp [Walk.support_append,hp,hq]

/-- At the last swap the first tile leaves the initial hole again. -/
lemma returning {l : List V} (hd : (u :: l).Nodup) :
    (u :: (l ++ [u])).formPerm = l.formPerm := by
  cases l with
  | nil => simp; rfl
  | cons x l =>
    have h := List.formPerm_rotate_one _ hd
    rw [List.rotate_cons_succ, List.rotate_zero] at h
    rw [List.cons_append, List.formPerm_cons_cons, ← List.cons_append, h,
      List.formPerm_cons_cons, ← mul_assoc, swap_mul_self, one_mul]

lemma round_mem (p : G.Walk u u) {l : List V}
    (hp : p.support = u :: (l ++ [u])) (hd : (u :: l).Nodup) :
    l.formPerm ∈ loops G u := by
  refine ⟨p.reverse,?_⟩
  rw [motion_reverse, motion, hp, inv_inv, returning hd]

lemma pair_mem (ha : Way G u v a) (hb : Way G u v b)
    (hd : (u :: v :: (a ++ b)).Nodup) :
    (a ++ [v] ++ b.reverse).formPerm ∈ loops G u := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  apply round_mem _ (around p q hp hq)
  simp [List.nodup_append] at hd ⊢
  grind

omit [DecidableEq V] in
lemma cycle_of_pair (p q : G.Walk u v)
    (hp : p.support = u :: (a ++ [v])) (hq : q.support = u :: (b ++ [v]))
    (hd : (u :: v :: (a ++ b)).Nodup) (hlen : 0 < a.length + b.length) :
    (p.append q.reverse).IsCycle := by
  have hs := around p q hp hq
  have hl := Walk.length_support (p.append q.reverse)
  rw [hs] at hl
  simp only [List.length_cons,List.length_append,List.length_reverse,List.length_nil] at hl
  have len : 3 ≤ (p.append q.reverse).length := by omega
  have hh : ¬ (p.append q.reverse).Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, and_iff_left len,
    Walk.isPath_def, Walk.support_tail_of_not_nil _ hh, hs, List.tail_cons]
  simp [List.nodup_append] at hd ⊢
  grind

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Ways
