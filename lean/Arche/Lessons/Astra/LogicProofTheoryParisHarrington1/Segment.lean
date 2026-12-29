import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Bounded
import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Axioms

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Segment
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Closure Coding Facts Packed Bounded Axioms
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Matrix

variable {M : Str X} {h : ℕ → X}

/-- Step 4. Fix a single tuple of bounds that works for all candidates up
through d. Transfer leastness for the primitive recursive failure test. -/
theorem induction_scheme [LinearOrder X] (t : M.Arithmetic) (o : Matches M)
    (s : Sequence M h) (c : M.Closed (M.Segment h)) : Induction (M.restrict c) := by
  intro j A p base stepCase d
  by_contra fail
  obtain ⟨k,g,e⟩ := formula t o s c A
  obtain ⟨i,hi⟩ := pair_mem c d.property (code_mem c (up p) (fun l => (p l).property))
  let z := h ∘ run i k
  let y := code M (up p)
  obtain ⟨f,w⟩ := failure t g
  have uniform (x : M.Segment h) (r : x.val ≤ d.val) :
      holds M f (Fin.cons y z) x.val ↔ ¬ (M.restrict c).sat (Fin.snoc p x) A := by
    have q := e (Fin.snoc p x) i
    rw [up_snoc,code_snoc] at q
    have low : pair M x.val y < h i :=
      ((pair_strict t o y).monotone r).trans_lt ((o _ _).mp hi)
    exact (w _ _ _).trans (not_congr (q ((o _ _).mpr low) _ (run_later i k)).symm)
  have pd := (uniform d le_rfl).mpr fail
  obtain ⟨u,hu,minimal⟩ := least t o f (Fin.cons y z) ⟨_,pd⟩
  have ud := minimal d.val pd
  have ne : u ≠ M.zero := by
    intro eq
    subst u
    have ze : (M.restrict c).zero.val = M.zero := by
      change M.fn .zero _ = M.fn .zero _
      congr 1; exact Subsingleton.elim _ _
    rw [← ze] at ud hu
    exact (uniform (M.restrict c).zero ud).mp hu base
  obtain ⟨v,rfl⟩ := previous t u ne
  have vd := (step t o v).le.trans ud
  let b : M.Segment h := ⟨v,down o vd d.property⟩
  have good : (M.restrict c).sat (Fin.snoc p b) A := by
    by_contra bad
    exact (step t o v).not_ge (minimal v ((uniform b vd).mpr bad))
  exact (uniform ((M.restrict c).succ b) ud).mp hu (stepCase b good)

/-- The initial segment of the given sequence is closed under every
symbol, and with precisely those restrictions models all axioms of PA. -/
theorem certificate (M : Str X) (t : M.Arithmetic) (h : ℕ → X) (s : Sequence M h) :
    ∃ c : M.Closed (M.Segment h), (M.restrict c).ModelPA := by
  classical
  let _ : IsStrictTotalOrder X M.lt := ordered t
  let _ : LinearOrder X := linearOrderOfSTO M.lt
  have o : Matches M := fun _ _ => Iff.rfl
  have c := closed t o s
  exact ⟨c,model t c (induction_scheme t o s c)⟩

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Segment
