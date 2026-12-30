import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1


variable {V : Type} {G : SimpleGraph V} {P Q R A B : List V} {x y u : V}


theorem first_ne {l : List V} (h : l.head? = some x) : l ≠ [] :=
  fun e => by rw [e] at h; contradiction

theorem last_ne {l : List V} (h : l.getLast? = some x) : l ≠ [] :=
  fun e => by rw [e] at h; contradiction

theorem long {l : List V} (h : 2 ≤ l.length) : l ≠ [] := by
  rintro rfl
  simp at h

theorem last_join (A : List V) {B : List V} (ne : B ≠ []) :
    (A ++ B).getLast? = B.getLast? := List.getLast?_append_of_ne_nil _ ne

theorem head_join (B : List V) {A : List V} (ne : A ≠ []) :
    (A ++ B).head? = A.head? := List.head?_append_of_ne_nil _ ne

theorem across (h : (A ++ B).IsChain G.Adj)
    (a : A.getLast? = some x) (b : B.head? = some y) : G.Adj x y :=
  (List.isChain_append.mp h).2.2 x a y b

theorem join (a : A.IsChain G.Adj) (b : B.IsChain G.Adj)
    (l : A.getLast? = some x) (r : B.head? = some y) (e : G.Adj x y) :
    (A ++ B).IsChain G.Adj := by
  apply a.append b
  intro v hv w hw
  obtain rfl : x = v := Option.some.inj (l.symm.trans hv)
  obtain rfl : y = w := Option.some.inj (r.symm.trans hw)
  exact e

theorem rev (h : P.IsChain G.Adj) : P.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

theorem revTour (h : Tour G P) : Tour G P.reverse :=
  ⟨List.nodup_reverse.mpr h.simple,fun x => List.mem_reverse.mpr (h.all x),rev h.path⟩

theorem split_unique {A B C D : List V} (nd : (A ++ x::B).Nodup)
    (e : A ++ x::B = C ++ x::D) : A=C ∧ B=D := by
  have aux {M N : List V} (hn : (x::M).Nodup) {L : List V}
      (he : x::M = L ++ x::N) : L = [] := by
    cases L with
    | nil => rfl
    | cons z L =>
      have k := (List.cons.inj he).2
      exact ((List.nodup_cons.mp hn).1 (by rw [k];simp)).elim
  rcases List.append_eq_append_iff.mp e with ⟨L,h,k⟩|⟨L,h,k⟩
  · have := aux nd.of_append_right k
    subst L
    exact ⟨by simpa using h.symm,(List.cons.inj k).2⟩
  · rw [e] at nd
    have := aux nd.of_append_right k
    subst L
    exact ⟨by simpa using h,(List.cons.inj k).2.symm⟩

theorem jump_uniq (nd : P.Nodup) (a : Jump G P x Q) (b : Jump G P x R) : Q = R := by
  obtain ⟨A,B,rfl,rfl,-⟩ := a
  obtain ⟨C,D,h,rfl,-⟩ := b
  obtain ⟨rfl,rfl⟩ := split_unique nd h
  rfl

theorem jump_tour (h : Tour G P) (d : Jump G P x Q) : Tour G Q := by
  obtain ⟨A,B,rfl,rfl,_,w,b,e⟩ := d
  have perm := ((List.reverse_perm B).cons x).append_left A
  refine ⟨perm.nodup_iff.mpr h.simple,fun z => perm.mem_iff.mpr (h.all z),?_⟩
  obtain ⟨l,r⟩ := List.isChain_split.mp h.path
  apply List.isChain_split.mpr
  refine ⟨l,(rev r.tail).cons ?_⟩
  intro z hz
  rw [List.head?_reverse,List.tail_cons,b] at hz
  obtain rfl : w = z := Option.some.inj hz
  exact e

theorem jump_head (d : Jump G P x Q) : Q.head? = P.head? := by
  obtain ⟨A,B,rfl,rfl,-⟩ := d
  cases A <;> rfl

theorem jump_rev (h : Tour G P) (d : Jump G P x Q) : Jump G Q x P := by
  obtain ⟨A,B,rfl,rfl,n,w,b,e⟩ := d
  have a := (List.isChain_split.mp h.path).2
  have u := List.head?_eq_some_head (long n)
  exact ⟨A,B.reverse,rfl,by simp, by simpa using n,_,by rw [List.getLast?_reverse]; exact u,
    a.rel_head? u⟩
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors

