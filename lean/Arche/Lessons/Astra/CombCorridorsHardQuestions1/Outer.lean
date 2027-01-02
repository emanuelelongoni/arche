import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cost
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Inflate

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Outer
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

def name (K : Block I) : O ⊕ Unit → O ⊕ I := Sum.map id (fun _ => K.pin 0)

theorem inflate_small (K : Block I) (A C : List O) (B : List I) :
    inflate (k O) (name K) (B.map Sum.inr) (small A C) = patch A B C := by
  have t (M : List O) : k O ∉ M.map Sum.inl := by simp [k]
  unfold small patch
  rw [plus,plus,plain (t A),plain (t C)]
  simp [inflate,k,name,Function.comp_def]

/-- Step 2. A reversal at an outside pivot can reverse the crossing
as a whole, but can never cut through it. -/
theorem far (e : Exact K) (m : Replaces H K P Z) (h : Room H point u v P)
    (d : Door (old H) (.inl u) P (.inl x) Q) (o : Exterior Q) :
    ∃ Y, Replaces H K Q Y ∧ Door (plug H K) (.inl u) Z (.inl x) Y := by
  obtain ⟨_,M,_,N,i,j,g,_,rfl,_⟩ := match_out e (advance h d) o
  obtain ⟨A,B,C,p,q,f,b,rfl,rfl⟩ := m
  obtain ⟨a,ha⟩ := some_head (last_ne f.enter)
  obtain ⟨w,hw⟩ := some_last (first_ne f.exitAt)
  have last : (inflate (k O) (name K) (B.map Sum.inr) (small A C)).getLast? =
      some (.inl w) := by rw [inflate_small];exact (extreme ha hw).2
  have ed : (plug H K).Adj (Sum.inl x) (.inl w) := target d.1 (extreme ha hw).2
  have l := lift_jump (T := plug H K) (by simp [k] : Sum.inl x ≠ k O)
    (by simpa using last_ne b.2 : B.map (@Sum.inr O I) ≠ []) h.1.1.simple d.1 last ed []
  obtain ⟨D,a1,b1⟩ := l
  obtain ⟨B',rfl⟩ : ∃ T : List I, D = T.map Sum.inr := by
    rcases a1 with rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨B.reverse,by simp⟩
  rw [inflate_small,inflate_small,List.nil_append,List.nil_append] at b1
  have eq := fixed e g (jump_tour (fill f b) b1)
  exact ⟨_,⟨M,B',N,i,j,g,eq.symm ▸ e.valid _ _ g.diff,rfl,rfl⟩,b1,fun v =>
    d.2 (congrArg Sum.inl (Sum.inl.inj v))⟩
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Outer

