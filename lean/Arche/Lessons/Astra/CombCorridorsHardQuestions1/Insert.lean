import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Whole
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Singleton
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleMap
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Degrees
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Determinism

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Insert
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
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Marker Arche.Lessons.Astra.CombCorridorsHardQuestions1.Segment
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Passing
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Through
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cycle Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleMap


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {P Q R : List (O ⊕ Unit)} {A C : List O} {B : List I} {Z Y W : List (O ⊕ I)}
  {u x y : O} {v : O ⊕ Unit} {t s : Port → ℕ}

variable {M N : List (O ⊕ I)} {L : List (O ⊕ Unit)} {n : ℕ}

theorem end_same (m : Replaces H K P Z) :
    ∃ x : O, P.getLast? = some (.inl x) ∧ Z.getLast? = some (.inl x) := by
  obtain ⟨A,B,C,p,q,f,_,rfl,rfl⟩ := m
  obtain ⟨i,a⟩ := some_head (last_ne f.enter)
  obtain ⟨j,b⟩ := some_last (first_ne f.exitAt)
  exact ⟨j,(extreme a b).2,(extreme a b).2⟩

theorem first_door (o : Exterior Z) (a : Walk H K u Z M W n) (b : Walk H K u Z N Y n)
    (eq : M.head?.map proj = N.head?.map proj) :
    M.head? = N.head? := by
  obtain ⟨x,hx⟩ := o
  have adj {T U : List (O ⊕ I)} {n} (s : Walk H K u Z T U n) {i}
      (h : T.head? = some i) : (plug H K).Adj (.inl x) i := by
    cases s with
    | nil => contradiction
    | @cons _ _ _ j _ _ d _ _ =>
      have ji : j = i := Option.some.inj h
      subst j
      exact (target d.1 hx).symm
  cases h : M.head? <;> cases g : N.head? <;> rw [h,g] at eq
  · contradiction
  · contradiction
  · exact congrArg some (Degrees.unique_adj (adj a h) (adj b g) (Option.some.inj eq))

/-- The matching ends are the same outside vertex. Projecting the
first pivot therefore identifies exactly the initial edge, with k
standing for the appropriate pin. Include the empty walk. -/
def Follows (H : Host O) (K : Block I) (u : O) (Z : List (O ⊕ I))
    (L : List (O ⊕ Unit)) (W : List (O ⊕ I)) (n : ℕ) :=
  ∃ M, Walk H K u Z M W n ∧ M.length = n ∧ M.head?.map proj = L.head? ∧
    ∀ N Y, Walk H K u Z N Y n → N.head?.map proj = L.head? → N = M ∧ Y = W

theorem follows (e : Exact K) [Finite I] (c : Cubic (old H))
    (m : Replaces H K P Z) (h : Room H point u v P)
    (a : ∃ M, Walk H K u Z M W n ∧ M.head?.map proj = L.head?) :
    Follows H K u Z L W n := by
  obtain ⟨M,w,f⟩ := a
  refine ⟨M,w,w.length,f,?_⟩
  intro N Y b eq
  have r := matched m h
  exact Determinism.deterministic (Degrees.cubic e c) r.1.1.1 b w
    (first_door r.2 b w (eq.trans f.symm)) rfl

/-- Name the vertex set of the old graph by O plus k, and number
its three distinct neighbours with the ports. The outside graph is
arbitrary. The new vertex set is O plus I. For the two bijections we
assert the actual substitution rule on each object. Walks have no
restrictions on repetitions beyond never using a door right back.
The choice of both lengths precedes even the choice of O. -/
theorem certificate [Finite I] (e : Exact K) :
    ∃ t s : Port → ℕ, (∀ p, 1 ≤ t p) ∧
      (Subsingleton I → ∀ p, t p = 1 ∧ s p = 0) ∧
      ∀ (O : Type) [Finite O] (H : Host O), Cubic (old H) →
        Cubic (plug H K) ∧
        (∃ f : Cycles (old H) ≃ Cycles (plug H K), ∀ E, Changes H point K E (f E)) ∧
        ∀ (u : O) (v : O ⊕ Unit), (old H).Adj (.inl u) v →
          ∃ f : Outside H point u v ≃ Outside H K u v,
            (∀ P, Replaces H K P.val (f P).val ∧
              ∃ x : O, P.val.getLast? = some (.inl x) ∧ (f P).val.getLast? = some (.inl x)) ∧
            ∀ (P Q : Outside H point u v) L n, Steps (Door (old H) (.inl u)) (cost H t s) P.val L Q.val n →
              Follows H K u (f P).val L (f Q).val n := by
  have prep : ∃ t s : Port → ℕ, (∀ p, 1 ≤ t p) ∧
      (Subsingleton I → ∀ p, t p = 1 ∧ s p = 0) ∧
      ((Subsingleton I ∧ t = fun _ => 1) ∧ s = (fun _ => 0) ∨
        (Injective K.pin ∧ ∀ p, Duration e p (t p) (s p))) := by
    by_cases h : Subsingleton I
    · exact ⟨fun _ => 1,fun _ => 0,fun _ => le_rfl,fun _ _ => ⟨rfl,rfl⟩,
        .inl ⟨⟨h,rfl⟩,rfl⟩⟩
    · have inj := injective_or_point e h
      choose t s d using times e inj
      exact ⟨t,s,fun p => (d p).1,fun a => (h a).elim,.inr ⟨inj,d⟩⟩
  obtain ⟨t,s,b,j,d⟩ := prep
  refine ⟨t,s,b,j,?_⟩
  intro O _ H c
  refine ⟨Degrees.cubic e c,cycles H e,?_⟩
  intro u v _
  obtain ⟨f,h⟩ := correspondence H e u v
  refine ⟨f,fun P => ⟨h P,end_same (h P)⟩,?_⟩
  intro P Q L n w
  apply follows e c (h P) P.property.1
  rcases d with ⟨⟨a,rfl⟩,rfl⟩|⟨inj,dur⟩
  · exact Singleton.whole (h P) (h Q) w
  · exact Whole.whole e inj dur (h P) (h Q) P.property.1 w
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Insert

