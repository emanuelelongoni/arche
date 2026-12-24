import Mathlib
import Arche.Lessons.Lambda.Glivenko

namespace Arche.Lessons.Lambda.FalseClassical
open Kripke F Glivenko

def V : Val Bool where
 v i w := i = 0 ∧ w = true
 mono := by
   rintro i w u l ⟨e,rfl⟩
   exact ⟨e,top_unique l⟩

def em := disj (p 0) (neg (p 0))
def dne := imp (neg (neg (p 0))) (p 0)
def peirce := imp (imp (imp (p 0) (p 1)) (p 0)) (p 0)

lemma fails : ¬ forces V em false ∧ ¬ forces V dne false ∧ ¬ forces V peirce false := by
 have noP : ¬ forces V (p 0) false := fun h => Bool.false_ne_true h.2
 have noNeg (w) : ¬ forces V (neg (p 0)) w :=
   fun h => h true le_top ⟨rfl,rfl⟩
 have nn : forces V (neg (neg (p 0))) false := fun w _ => noNeg w
 have ant : forces V (imp (imp (p 0) (p 1)) (p 0)) false := by
   intro w _ f
   have q := f true le_top ⟨rfl,rfl⟩
   exact False.elim (Nat.one_ne_zero q.1)
 exact ⟨fun h => Or.elim h noP (noNeg false),fun h => noP (h false le_rfl nn),
   fun h => noP (h false le_rfl ant)⟩

/-- logic.lambda.false-classical.witness, all three failures and the positive claims. -/
theorem witness :
 (∀ x ∈ [em,dne,peirce], ¬ forces V x false ∧ ¬ D ∅ x ∧
   (∀ v, holds v x) ∧ D ∅ (neg (neg x))) ∧
 (∀ x, D ∅ x → ∀ v, holds v x) := by
 constructor
 · intro x m
   have f : ¬ forces V x false := by
     simp only [List.mem_cons,List.not_mem_nil,or_false] at m
     rcases m with rfl|rfl|rfl
     · exact fails.1
     · exact fails.2.1
     · exact fails.2.2
   have t : ∀ v, holds v x := by
     intro v
     simp only [List.mem_cons,List.not_mem_nil,or_false] at m
     rcases m with rfl|rfl|rfl <;> simp [em,dne,peirce,holds,neg] <;> tauto
   exact ⟨f,fun d => f ((kripke _).mp d Bool V false),t,(glivenko x).mp t⟩
 · intro x d v
   let U : Val Unit := ⟨fun i _ => v i,fun _ _ _ _ => id⟩
   exact (topTruth U () (by simp) x).mp ((kripke x).mp d Unit U ())
end Arche.Lessons.Lambda.FalseClassical
