import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Enter
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Times

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Segment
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
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Enter Arche.Lessons.Astra.CombCorridorsHardQuestions1.Times


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {P Q R : List (O ⊕ Unit)} {A C : List O} {B : List I} {Z Y W : List (O ⊕ I)}
  {u x y : O} {v : O ⊕ Unit} {t s : Port → ℕ}

abbrev Walk (H : Host O) (K : Block I) (u : O) :=
  Steps (Door (plug H K) (.inl u)) unitCost

/-- At each join keep track of the first and last door by their
projected pivots, to exclude an immediate return. -/
def Stretch (H : Host O) (K : Block I) (u : O) (Z Y : List (O ⊕ I))
    (x y : O ⊕ Unit) (n : ℕ) :=
  ∃ L, Walk H K u Z L Y n ∧ L.head?.map proj = some x ∧ L.getLast?.map proj = some y

theorem two_sides {X : List (O ⊕ I)} {L : List I} {n}
    (a : Door (plug H K) (.inl u) Z (.inl x) W)
    (w : Walk H K u W (L.map Sum.inr) X n)
    (b : Door (plug H K) (.inl u) X (.inl y) Y) (ne : x ≠ y) :
    Stretch H K u Z Y (.inl x) (.inl y) (1+(1+n)) := by
  have t := concat w (single b) (by simp)
  have no : (Sum.inl x : O ⊕ I) ∉ (L.map Sum.inr ++ [Sum.inl y]).head? := by
    cases L with
    | nil => simp [Ne.symm ne]
    | cons => simp
  rw [add_comm 1 n]
  refine ⟨_,.cons a t no,rfl,?_⟩
  rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_concat]; rfl

theorem stay (e : Exact K) (times : ∀ i, Duration e i (t i) (s i))
    (m : Replaces H K P Z) (l : Replaces H K R Y)
    (h : Room H point u v P) (o : Q.getLast? = some (k O))
    (d : Door (old H) (.inl u) P (.inl x) Q)
    (b : Door (old H) (.inl u) Q (.inl y) R) (ne : x ≠ y) :
    Stretch H K u Z Y (.inl x) (.inl y) (1+(1+s (entry H Q))) := by
  obtain ⟨M,q,p,n,j,ex,eq,a⟩ := approach e m d o
  have g : Door (old H) (.inl u) R (.inl y) Q :=
    ⟨jump_rev (advance h d).1.1 b.1,b.2⟩
  obtain ⟨N,i,r,k',hN,ey,en,f⟩ := approach e l g o
  obtain rfl : M=N := List.map_injective_iff.mpr Sum.inl_injective
    (List.append_left_injective [k O] (eq.symm.trans en))
  have ei : i=q := H.link.injective (Option.some.inj (hN.symm.trans j))
  subst i
  have tr : Trio q p r := ⟨n,k',fun z => ne (by rw [ex,ey,z])⟩
  obtain ⟨L,hL⟩ := ((times q).2 p r tr).2
  have rr := (matched l (advance (advance h d) b)).1
  rw [eq,entry_last j]
  exact two_sides a (inside_steps hL M) ⟨jump_rev rr.1.1 f.1,f.2⟩ ne
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Segment

