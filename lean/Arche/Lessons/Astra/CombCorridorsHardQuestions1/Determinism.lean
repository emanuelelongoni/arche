import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Determinism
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


variable {V : Type} {G : SimpleGraph V} {P Q R A B : List V} {x y u : V}

variable {D S L M : List V} {n m : ℕ}

theorem next_unique (c : Cubic G) (a : Tour G P) (r : Jump G P x Q)
    (w : Steps (Door G u) unitCost P L R n) (b : Steps (Door G u) unitCost P M S m)
    (ne : x ∉ L.head?) (nf : x ∉ M.head?) (eq : n=m) : L.head? = M.head? := by
  cases w with
  | nil =>
    cases b with
    | nil => rfl
    | cons => unfold unitCost at eq; omega
  | @cons _ _ _ i _ _ d _ _ =>
    cases b with
    | nil => simp [unitCost] at eq
    | @cons _ _ _ j _ _ e _ _ =>
      obtain ⟨z,tz⟩ := some_last (List.ne_nil_of_mem (a.all x))
      let : Nontrivial V := ⟨x,z,(target r tz).ne⟩
      have count := Choices.count a tz
      rw [c] at count
      obtain ⟨p,q,_,all⟩ := Set.ncard_eq_two.mp count
      have either {y T} (h : Jump G P y T) : y=p ∨ y=q := by
        have m : y ∈ choices G P := ⟨T,h⟩
        rwa [all,Set.mem_insert_iff,Set.mem_singleton_iff] at m
      have h := either r
      have s := either d.1
      have t := either e.1
      have u : i ≠ x := fun v => ne (congrArg some v)
      have v : j ≠ x := fun v => nf (congrArg some v)
      exact congrArg some (show i=j from by grind)

/-- The first door fixes the entire non-backtracking walk of a given
length in a cubic graph. This also covers a walk going around a loop. -/
theorem deterministic (c : Cubic G) (a : Tour G P)
    (w : Steps (Door G u) unitCost P L R n) (b : Steps (Door G u) unitCost P M S m)
    (f : L.head? = M.head?) (eq : n=m) : L = M ∧ R = S := by
  induction w generalizing M S m with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl⟩
    | cons => contradiction
  | @cons P Q R i xs k d w avoid ih =>
    cases b with
    | nil => contradiction
    | @cons _ T _ j ys l e b ne =>
      have ij : i = j := Option.some.inj f
      subst j
      have qt := jump_uniq a.simple d.1 e.1
      subst T
      have h := jump_tour a d.1
      have kl : k=l := Nat.add_left_cancel eq
      have head := next_unique c h (jump_rev a d.1) w b avoid ne kl
      obtain ⟨s,t⟩ := ih h b head kl
      exact ⟨congrArg (List.cons _) s,t⟩
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Determinism

