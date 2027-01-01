import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Through

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Whole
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


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {P Q R : List (O ⊕ Unit)} {A C : List O} {B : List I} {Z Y W : List (O ⊕ I)}
  {u x y : O} {v : O ⊕ Unit} {t s : Port → ℕ}

variable {L : List (O ⊕ Unit)} {i j : O ⊕ Unit} {n : ℕ}

theorem two_steps (e : Exact K) (dur : ∀ a, Duration e a (t a) (s a))
    (m : Replaces H K P Z) (h : Room H point u v P)
    (d : Door (old H) (.inl u) P i Q) (o : ¬ Exterior Q)
    (b : Door (old H) (.inl u) Q j R) (ne : i ≠ j) :
    ∃ Y, Replaces H K R Y ∧
      Stretch H K u Z Y i j (cost H t s P i + cost H t s Q j) := by
  have g := advance h d
  have eq := to_k g o
  have f : Door (old H) (.inl u) Q i P := ⟨jump_rev h.1.1 d.1,d.2⟩
  obtain ⟨x,rfl⟩ := (at_k g eq f).2
  obtain ⟨a,y,rfl⟩ := at_k g eq b
  obtain ⟨Y,l⟩ := match_out e (advance g b) a
  rw [cost_out (old_out m),cost_in eq]
  exact ⟨Y,l,stay e dur m l h eq d b (fun t => ne (congrArg Sum.inl t))⟩

/-- Step 5. Cut only at exterior rooms. A non-exterior first
destination always has a successor, and that successor is exterior. -/
theorem whole [Finite I] (e : Exact K) (inj : Injective K.pin)
    (dur : ∀ a, Duration e a (t a) (s a)) (m : Replaces H K P Z)
    (l : Replaces H K R W) (h : Room H point u v P)
    (w : Steps (Door (old H) (.inl u)) (cost H t s) P L R n) :
    ∃ M, Walk H K u Z M W n ∧ M.head?.map proj = L.head? := by
  induction len : L.length using Nat.strong_induction_on generalizing P Z L n with
  | ind k ih =>
  cases w with
  | nil =>
    obtain rfl := match_one e m l
    exact ⟨[],.nil _,rfl⟩
  | @cons _ X _ i xs a d w avoid =>
    by_cases o : Exterior X
    · obtain ⟨Y,r,b⟩ := one e inj dur m h d o
      obtain ⟨M,f,tg⟩ := ih xs.length (by simp only [List.length_cons] at len; omega) r (advance h d) w rfl
      exact glue b f tg avoid
    · cases w with
      | nil => exact (o (old_out l)).elim
      | @cons _ T _ j ys z d' w' avoid' =>
        have ne : i ≠ j := fun b => avoid (congrArg some b.symm)
        obtain ⟨Y,r,b⟩ := two_steps e dur m h d o d' ne
        obtain ⟨M,f,tg⟩ := ih ys.length (by simp only [List.length_cons] at len; omega) r (advance (advance h d) d') w' rfl
        rw [← add_assoc]
        exact glue b f tg avoid'
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Whole

