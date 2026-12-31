import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Coding
import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Matrix

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Packed
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Represent Primitive Facts Coding
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Matrix

variable {M : Str X} {S : Set X}

lemma atom (t : M.Arithmetic) (s u : Term n) :
    Test M (fun a : Vec X 1 => M.sat (read M n (a 0)) (.eq s u)) :=
  test_eq t (term M s) (term M u)

/-- The quantifier-free matrix can be tested using the tuple code alone. -/
lemma matrix (t : M.Arithmetic) {A : Form n} (q : QF A) :
    Test M (fun a : Vec X 1 => M.sat (read M n (a 0)) A) := by
  induction q with
  | eq s u => exact atom t s u
  | ne s u => exact (atom t s u).neg t
  | and _ _ v w => exact v.and t w
  | or _ _ v w =>
    refine (((v.neg t).and t (w.neg t)).neg t).congr ?_
    intro a; rw [Str.sat]; tauto

lemma prefix_neg (t : M.Arithmetic) (g : Sym (k+1)) :
    ∃ f : Sym (k+1), ∀ z x, holds M f z x ↔ ¬ holds M g z x := by
  obtain ⟨f,e⟩ := Test.neg (M := M) (P := fun a => M.fn g a = M.zero)
    ⟨g,fun _ => Iff.rfl⟩ t
  exact ⟨f,fun z x => e (Fin.cons x z)⟩

lemma packed (t : M.Arithmetic) (g : Sym (k+1)) (i j : Fin n) (r : Fin k → Fin n) :
    Test M (fun b => holds M g (b ∘ r) (pair M (b i) (b j))) := by
  refine test_eq t (app (a := fun a => Fin.cons (pair standard (a i) (a j)) (a ∘ r))
    (b := fun b => Fin.cons (pair M (b i) (b j)) (b ∘ r)) g ?_) zero
  intro l
  refine Fin.cases ?_ (fun u => ?_) l
  · simp only [Fin.cons_zero]
    exact (var i).binary ps (var j)
  · simp only [Fin.cons_succ]; exact var (r u)

/-- Prepend an existential quantifier bounded by the first of k+1 markers.
The new variable is paired with the old code for the test with k markers. -/
theorem search (t : M.Arithmetic) (g : Sym (k+1)) :
    ∃ f : Sym (k+2), ∀ (z : Vec X k) y x, holds M f (Fin.cons y z) x ↔
      ∃ b, M.lt b y ∧ holds M g z (pair M b x) := by
  let i := (0 : Fin (k+2))
  have p := packed t g (Fin.last (k+2)) i.castSucc
    (fun u => u.succ.succ.castSucc)
  obtain ⟨f,e⟩ := Test.bounded t p (1 : Fin (k+2))
  refine ⟨f,fun z y x => ?_⟩
  let a : Vec X (k+2) := Fin.cons x (Fin.cons y z)
  have tail (b : X) : Fin.snoc a b ∘ (fun u : Fin k => u.succ.succ.castSucc) = z := by
    funext j
    simp only [Function.comp_apply,Fin.snoc_castSucc,a,Fin.cons_succ]
  have w := e a
  simp only [tail,Fin.snoc_last,Fin.snoc_castSucc] at w
  exact w

/-- Turn failure of the fixed test into a test with the candidate
counterexample as first argument, followed by the parameters. -/
theorem failure (t : M.Arithmetic) (g : Sym (k+1)) :
    ∃ f : Sym (k+2), ∀ (z : Vec X k) y x, holds M f (Fin.cons y z) x ↔
      ¬ holds M g z (pair M x y) := by
  obtain ⟨f,e⟩ := (packed (n := k+2) t g 0 1 (fun i => i.succ.succ)).neg t
  refine ⟨f,fun z y x => ?_⟩
  have tail : Fin.cons x (Fin.cons y z) ∘ (fun u : Fin k => u.succ.succ) = z := by
    funext j; simp only [Function.comp_apply,Fin.cons_succ]
  have w := e (Fin.cons x (Fin.cons y z))
  simp only [tail] at w
  exact w

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Packed
