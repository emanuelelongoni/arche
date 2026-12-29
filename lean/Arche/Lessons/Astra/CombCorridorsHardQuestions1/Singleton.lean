import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Through

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Singleton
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
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Outer


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {P Q R : List (O ⊕ Unit)} {A C : List O} {B : List I} {Z Y W : List (O ⊕ I)}
  {u x y : O} {v : O ⊕ Unit} {t s : Port → ℕ}

theorem adjacent [Subsingleton I] (K : Block I) (a b : O ⊕ Unit) (d : (old H).Adj a b) :
    (plug H K).Adj (name K a) (name K b) := by
  cases a <;> cases b
  · exact d
  · obtain ⟨p,h,_⟩ := d; exact ⟨p,h,Subsingleton.elim _ _⟩
  · obtain ⟨p,h,_⟩ := d; exact ⟨p,h,Subsingleton.elim _ _⟩
  · exact (d.ne rfl).elim

theorem single_name [Subsingleton I] (m : Replaces H K P Z) : Z = P.map (name K) := by
  obtain ⟨A,B,C,p,q,f,b,rfl,rfl⟩ := m
  have he : B = [K.pin 0] := by
    obtain ⟨L,hL⟩ := List.head?_eq_some_iff.mp b.1.2
    have nd := b.1.1.simple
    rw [hL] at nd ⊢
    cases L with
    | nil => rw [Subsingleton.elim (K.pin p) (K.pin 0)]
    | cons i L => exact ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl (Subsingleton.elim _ _)))).elim
  simp [small,patch,he,name,Function.comp_def]

theorem cancel (K : Block I) : LeftInverse proj (name (O := O) K) := by
  rintro (x|i) <;> rfl

theorem rename_steps [Subsingleton I] (K : Block I) {L n}
    (w : Steps (Door (old H) (.inl u)) (cost H (fun _ => 1) (fun _ => 0)) P L R n) :
    Walk H K u (P.map (name K)) (L.map (name K)) (R.map (name K)) n := by
  have fi := (cancel (O := O) K).injective
  induction w with
  | nil => exact .nil _
  | @cons P Q R i xs n d w avoid ih =>
    rw [show cost H (fun _ => 1) (fun _ => 0) P i = 1 by simp [cost]]
    exact .cons ⟨Inflate.rename [] (adjacent K) d.1,fun v => d.2 (fi v)⟩ ih
      (not_first fi avoid)

theorem whole [Subsingleton I] (m : Replaces H K P Z)
    (l : Replaces H K R W) {L n}
    (w : Steps (Door (old H) (.inl u)) (cost H (fun _ => 1) (fun _ => 0)) P L R n) :
    ∃ M, Walk H K u Z M W n ∧ M.head?.map proj = L.head? := by
  rw [single_name m,single_name l]
  refine ⟨_,rename_steps K w,?_⟩
  cases L with
  | nil => rfl
  | cons i => exact congrArg some (cancel K i)
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Singleton

