import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cost
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Inflate

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Enter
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

theorem split_small (A C : List O) :
    small A C = A.map Sum.inl ++ k O :: C.map Sum.inl := by
  simp [small,patch,List.append_assoc,k]

theorem enters (f : Frame H A C p q)
    (d : Jump (old H) (small A C) (.inl x) Q) (o : Q.getLast? = some (k O)) :
    x = H.link p ∧ Q = (A ++ C.reverse).map Sum.inl ++ [k O] := by
  have t := fill f (point_cross p q)
  obtain ⟨L,D,a,rest⟩ := d
  obtain ⟨b,_,h⟩ := jump_ends t (show Jump (old H) (small A C) (.inl x) Q from ⟨L,D,a,rest⟩) a
  obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp (h.symm.trans o)
  have he : A.map Sum.inl ++ k O :: C.map Sum.inl = (L ++ [Sum.inl x]) ++ k O :: T := by
    rw [← split_small,a,List.append_assoc]; rfl
  have nd : (small A C).Nodup := t.simple
  rw [split_small] at nd
  obtain ⟨left,rfl⟩ := split_unique nd he
  have atEnd := lm (@Sum.inl O Unit) f.enter
  rw [left,List.getLast?_concat] at atEnd
  exact ⟨Sum.inl.inj (Option.some.inj atEnd),by simp [b,left,List.append_assoc]⟩

/-- Step 4, used in both directions. The end k is obtained exactly
when the pivot lies immediately before k. Reverse the crossing too. -/
theorem approach (e : Exact K) (m : Replaces H K P Z)
    (d : Door (old H) (.inl u) P (.inl x) Q) (o : Q.getLast? = some (k O)) :
    ∃ (M : List O) (q p : Port) (n : q ≠ p), M.getLast? = some (H.link q) ∧
      x = H.link p ∧ Q = M.map Sum.inl ++ [k O] ∧
      Door (plug H K) (.inl u) Z (.inl x)
        (M.map Sum.inl ++ (e.cross q p n).map Sum.inr) := by
  obtain ⟨A,B,C,p,q,f,b,rfl,rfl⟩ := m
  obtain ⟨rfl,z⟩ := enters f d.1 o
  have c : C.reverse.getLast? = some (H.link q) := by rw [List.getLast?_reverse,f.exitAt]
  refine ⟨A++C.reverse,q,p,f.diff.symm,(last_join _ (last_ne c)).trans c,rfl,z,?_,
    fun i => d.2 (congrArg Sum.inl (Sum.inl.inj i))⟩
  obtain ⟨a,ha⟩ := some_head (last_ne f.enter)
  obtain ⟨w,hw⟩ := some_last (first_ne f.exitAt)
  have ed : (plug H K).Adj (.inl (H.link p)) (.inl w) := target d.1 (extreme ha hw).2
  obtain ⟨L,hL⟩ := List.getLast?_eq_some_iff.mp f.enter
  have ne := lm (@Sum.inl O I) hw
  have len : 2 ≤ (B.map (@Sum.inr O I) ++ C.map Sum.inl).length := by
    have := List.length_pos_iff.mpr (last_ne b.2)
    have := List.length_pos_iff.mpr (last_ne hw)
    simp only [List.length_append,List.length_map]
    omega
  refine ⟨L.map Sum.inl,B.map Sum.inr ++ C.map Sum.inl,?_,?_,len,_,
    (last_join _ (last_ne ne)).trans ne,ed⟩
  · simp [patch,hL,List.append_assoc]
  · rw [e.unique f.diff b,← cross_rev e f.diff]
    simp [hL,List.append_assoc]

theorem inside_steps {S T L : List I} {n}
    (walk : Local K.net S L T n) (M : List O) :
    Steps (Door (plug H K) (.inl u)) unitCost (M.map Sum.inl ++ S.map Sum.inr)
      (L.map Sum.inr) (M.map Sum.inl ++ T.map Sum.inr) n := by
  induction walk with
  | nil => exact .nil _
  | cons d _ a ih =>
    exact .cons ⟨Inflate.rename _ (fun _ _ h => h) d,by simp⟩ ih
      (not_first Sum.inr_injective a)
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Enter

