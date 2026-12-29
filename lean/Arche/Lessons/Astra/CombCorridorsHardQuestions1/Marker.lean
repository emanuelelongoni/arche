import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cost
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Inflate

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Marker
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Routes Arche.Lessons.Astra.CombCorridorsHardQuestions1.Choices
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Ports Arche.Lessons.Astra.CombCorridorsHardQuestions1.Tips Arche.Lessons.Astra.CombCorridorsHardQuestions1.Corridor
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Leaves
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Slice
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cut
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Patch
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Inflate Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cost


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {P Q R : List (O ⊕ Unit)} {A C : List O} {B : List I} {Z Y W : List (O ⊕ I)}
  {u x y : O} {v : O ⊕ Unit} {t s : Port → ℕ}

variable {N : List O} {L M : List (Unit ⊕ I)} {i : I}

def face (C N : List O) := N=C ∨ N=C.reverse

theorem flip (a : face C N) : face C.reverse N := by
  simp only [face,List.reverse_reverse]; exact Or.symm a

theorem next_face (a : face C N) : face C N.reverse := by
  rcases a with rfl|rfl <;> simp [face]

theorem nonempty_face (a : face C N) (n : C ≠ []) : N ≠ [] := by
  rcases a with rfl|rfl <;> simpa using n

def into (K : Block I) : Unit ⊕ I → O ⊕ I :=
  Sum.elim (fun _ => .inr (K.pin 0)) Sum.inr

abbrev body (K : Block I) (N : List O) (L : List (Unit ⊕ I)) :=
  inflate (marker I) (into K) (N.map Sum.inl) L

abbrev expand (K : Block I) (A N : List O) (L : List (Unit ⊕ I)) :=
  A.map Sum.inl ++ body K N L

theorem at_leaf (e : Exact K) (n : p ≠ q) (N : List O) :
    body K N (leaf e p q n) = (e.cross p q n).map Sum.inr ++ N.map Sum.inl := by
  unfold body leaf
  rw [plus,plain (show marker I ∉ (e.cross p q n).map Sum.inr by simp [marker])]
  simp [inflate,into,Function.comp_def]

theorem unpack (e : Exact K) (n : p ≠ q) (A N : List O) :
    expand K A N (leaf e p q n) = patch A (e.cross p q n) N := by
  unfold expand
  rw [at_leaf,← List.append_assoc]
  rfl

/-- At a leaf the outside run must start at the link of the last pin.
This fixes which direction the run is read. -/
theorem orientation (e : Exact K) (inj : Injective K.pin) (tr : Trio p q r)
    (endC : C.getLast? = some (H.link r)) (cn : face C N)
    (h : Tour (plug H K) (expand K A N (leaf e p q tr.1))) : N=C := by
  rcases cn with a|a
  · exact a
  rw [a,unpack] at h
  have t := lm (@Sum.inr O I) (e.valid _ _ tr.1).2
  have st : C.reverse.head? = some (H.link r) := by rw [List.head?_reverse,endC]
  obtain ⟨j,v,b⟩ := across h.path ((last_join _ (last_ne t)).trans t) (hm _ st)
  exact (tr.2.2 ((inj b).trans (H.link.injective v).symm)).elim

theorem other_pin (e : Exact K) (tr : Trio p q r)
    (d : Jump (aux K p) (leaf e p q tr.1) (.inr i) M) : i = K.pin r := by
  have a := (pair_adj tr _).mp (target d (w := marker I) List.getLast?_concat).symm
  have last := lm (@Sum.inr Unit I) (e.valid _ _ tr.1).2
  obtain ⟨Y,eq⟩ := List.getLast?_eq_some_iff.mp last
  have split : leaf e p q tr.1 = Y ++ [.inr (K.pin q),marker I] := by
    rw [leaf,eq,List.append_assoc]; rfl
  exact Sum.inr.inj (a.resolve_left (prev d (leaf_root e tr.1).1.simple split))

theorem lifted_edge (e : Exact K) (inj : Injective K.pin) (tr : Trio p q r)
    (begC : C.head? = some (H.link q)) (endC : C.getLast? = some (H.link r))
    (cn : face C N) (h : Tour (plug H K) (expand K A N L))
    (z : Root (aux K p) (.inr (K.pin p)) L)
    (d : Jump (aux K p) L (.inr i) M) :
    ∃ w, (body K N L).getLast? = some w ∧ (plug H K).Adj (.inr i) w := by
  obtain ⟨w,hw⟩ := some_last (first_ne z.2)
  cases w with
  | inr j => exact ⟨.inr j,tip hw (by simp [marker]) (into K) _,target d hw⟩
  | inl a =>
    rcases leaf_end e tr z hw with eq|eq
    · subst L
      have orient := orientation e inj tr endC cn h
      rw [orient,at_leaf,other_pin e tr d]
      have t := lm (@Sum.inl O I) endC
      exact ⟨_,(last_join _ (last_ne t)).trans t,r,rfl,rfl⟩
    · subst L
      have last : C.reverse.getLast? = some (H.link q) := by rw [List.getLast?_reverse,begC]
      have orient := orientation e inj (exchange tr) last (flip cn) h
      rw [orient,at_leaf,other_pin e (exchange tr) d]
      have t := lm (@Sum.inl O I) last
      exact ⟨_,(last_join _ (last_ne t)).trans t,q,rfl,rfl⟩
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Marker

