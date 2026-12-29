import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Outer
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Passing

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Through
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


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {P Q R : List (O ⊕ Unit)} {A C : List O} {B : List I} {Z Y W : List (O ⊕ I)}
  {u x y : O} {v : O ⊕ Unit} {t s : Port → ℕ}

theorem pivot_k (f : Frame H A C p q) (d : Jump (old H) (small A C) (k O) Q) :
    Q = small A C.reverse ∧ ∃ r, Trio p q r ∧ C.getLast? = some (H.link r) ∧
      Frame H A C.reverse p r := by
  have t := fill f (point_cross p q)
  obtain ⟨eq,n,_⟩ := jump_ends t d (split_small A C)
  have out : Q = small A C.reverse := by rw [split_small,eq,List.map_reverse]
  obtain ⟨a,ha⟩ := some_head (last_ne f.enter)
  obtain ⟨w,hw⟩ := some_last (first_ne f.exitAt)
  obtain ⟨r,rfl,_⟩ := target d (extreme ha hw).2
  have g := jump_tour t d
  rw [out] at g
  have tip : C.reverse.head? = some (H.link r) := by rw [List.head?_reverse,hw]
  obtain ⟨i,j,h,_⟩ := parse g (last_ne f.enter) (first_ne tip)
  have ip := H.link.injective (Option.some.inj (h.enter.symm.trans f.enter))
  have jr := H.link.injective (Option.some.inj (h.exitAt.symm.trans tip))
  subst i;subst j
  rw [List.length_map] at n
  exact ⟨out,r,⟨f.diff,h.diff,fun a => ends_ne f.simple.of_append_right n f.exitAt hw
    (congrArg H.link a)⟩,hw,h⟩

variable {i j : O ⊕ Unit}

theorem one [Finite I] (e : Exact K) (inj : Injective K.pin)
    (dur : ∀ a, Duration e a (t a) (s a)) (m : Replaces H K P Z) (h : Room H point u v P)
    (d : Door (old H) (.inl u) P i Q) (o : Exterior Q) :
    ∃ Y, Replaces H K Q Y ∧ Stretch H K u Z Y i i (cost H t s P i) := by
  have op := old_out m
  cases i with
  | inl x =>
    obtain ⟨Y,l,b⟩ := Outer.far e m h d o
    rw [cost_out op]
    exact ⟨Y,l,_,single b,rfl,rfl⟩
  | inr a =>
    change ∃ _, _ ∧ Stretch _ _ _ _ _ (k O) (k O) (cost _ _ _ _ (k O))
    rw [cost_pass op]
    obtain ⟨A,B,C,p,q,f,b,rfl,rfl⟩ := m
    obtain ⟨eq,r,tr,endC,g⟩ := pivot_k f d.1
    rw [entry_small f.enter,e.unique f.diff b]
    exact ⟨_,⟨A,_,C.reverse,p,r,g,e.valid _ _ tr.2.1,eq,rfl⟩,
      passing e inj tr (dur p) f endC⟩

/-- Concatenation at an exterior room. The other incident door is
recognisable already after contraction. -/
theorem glue {M : List (O ⊕ I)} {L : List (O ⊕ Unit)} {n m}
    (a : Stretch H K u Z Y i j n) (b : Walk H K u Y M W m)
    (f : M.head?.map proj = L.head?) (avoid : j ∉ L.head?) :
    ∃ T, Walk H K u Z T W (n+m) ∧ T.head?.map proj = some i := by
  obtain ⟨S,h,first,last⟩ := a
  have nS : S ≠ [] := by rintro rfl; contradiction
  refine ⟨S++M,concat h b ?_,by rw [head_join _ nS,first]⟩
  intro x hx hx'
  rw [← f, hx'] at avoid
  rw [hx] at last
  exact avoid last
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Through

