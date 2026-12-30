import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cost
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


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {P Q R : List (O ⊕ Unit)} {A C : List O} {B : List I} {Z Y W : List (O ⊕ I)}
  {u x y : O} {v : O ⊕ Unit} {t s : Port → ℕ}

/-- The last outside vertex before k selects the entry port. Every use
of this value below has such an entry, and the links are injective. -/
def entry (H : Host O) (P : List (O ⊕ Unit)) : Port :=
  invFun (fun p => some (Sum.inl (H.link p) : O ⊕ Unit)) (P.takeWhile Sum.isLeft).getLast?

theorem entry_small (h : A.getLast? = some (H.link p)) (C : List O) :
    entry H (small A C) = p := by
  unfold entry small
  rw [firstPart _ _ (by simp),lm _ h]
  exact Function.leftInverse_invFun (show Injective (fun i =>
    some (Sum.inl (H.link i) : O ⊕ Unit)) from
    fun _ _ f => H.link.injective (Sum.inl.inj (Option.some.inj f))) p

theorem entry_last (h : A.getLast? = some (H.link p)) :
    entry H (A.map Sum.inl ++ [k O]) = p := by
  simpa [small,patch,k] using entry_small h []

/-- Each door has its ordinary or through-piece charge. Charge
a stay at k when departing. Neither terminal room has end k. -/
def cost (H : Host O) (t s : Port → ℕ) (P : List (O ⊕ Unit)) (x : O ⊕ Unit) :=
  (if x = k O then t (entry H P) else 1) +
  (if P.getLast? = some (k O) then s (entry H P) else 0)

theorem cost_out (o : Exterior P) :
    cost H t s P (.inl x) = 1 := by
  obtain ⟨z,hz⟩ := o
  simp [cost,k,hz]

theorem cost_pass (o : Exterior P) :
    cost H t s P (k O) = t (entry H P) := by
  obtain ⟨z,hz⟩ := o
  simp [cost,k,hz]

theorem cost_in (o : P.getLast? = some (k O)) :
    cost H t s P (.inl x) = 1 + s (entry H P) := by
  simp [cost,o,k]

theorem old_out (m : Replaces H K P Z) : Exterior P := by
  obtain ⟨A,B,C,p,q,f,_,rfl,_⟩ := m
  exact outside_patch (last_ne f.enter) (first_ne f.exitAt)

theorem to_k (m : Room H point u v P) (o : ¬ Exterior P) :
    P.getLast? = some (k O) := by
  obtain ⟨w,hw⟩ := some_last (first_ne m.1.2)
  cases w with
  | inl z => exact (o ⟨z,hw⟩).elim
  | inr i => exact hw

theorem at_k (m : Room H point u v P) (o : P.getLast? = some (k O))
    {i} (d : Door (old H) (.inl u) P i Q) :
    Exterior Q ∧ ∃ x, i = Sum.inl x := by
  constructor
  · by_contra n
    exact ends_differ m.1.1.simple d.1 (o.trans (to_k (advance m d) n).symm)
  · cases i with
    | inl x => exact ⟨x,rfl⟩
    | inr a => exact ((target d.1 o).ne rfl).elim
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cost

