import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Matrix

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Axioms
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Semantics
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Matrix
open Arche.Lessons.Undecidable.Ackermann (loop)

/-- The induction scheme with all its free parameters. -/
def Induction (D : Str X) : Prop :=
  ∀ ⦃j⦄ (A : Form (j+1)) (a : Vec X j),
    D.sat (Fin.snoc a D.zero) A →
    (∀ x, D.sat (Fin.snoc a x) A → D.sat (Fin.snoc a (D.succ x)) A) →
    ∀ x, D.sat (Fin.snoc a x) A

/-- Evaluation commutes with forming the tuple in the recursion equations. -/
lemma tuple (D : Str X) (a : Vec X n) (x : Term n) (u : Fin k → Term n) :
    (fun i => D.val a (Fin.cons (α := fun _ : Fin (k+1) => Term n) x u i)) =
    Fin.cons (α := fun _ : Fin (k+1) => X) (D.val a x) (fun j => D.val a (u j)) := by
  funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp only [Fin.cons_zero,Fin.cons_succ]

lemma ind_axiom (D : Str X) (ih : Induction D) (A : Form (n+1)) (a : Vec X n) :
    D.sat a (.imp (.and (A.sub (plug id .zero))
      (.all (.imp A (A.sub (plug Fin.castSucc (x_ (Fin.last n)).succ))))) (.all A)) := by
  simp only [sat_imp,Str.sat,sat_plug,val_zero,val_succ,val_x,Function.comp_id,Fin.snoc_last]
  rintro ⟨hb,hs⟩
  apply ih A a hb
  intro x
  have eq : Fin.snoc a x ∘ Fin.castSucc = a := by ext; simp
  simpa only [eq] using hs x

variable {M : Str X} {S : Set X}

/-- Handle every constructor of the repository's PA axioms. All cases
except induction are universal closures of quantifier-free formulas. -/
theorem axes (t : M.Arithmetic) (c : M.Closed S) (ih : Induction (M.restrict c))
    {A : Form n} (h : Ax n A) (a : Vec S n) : (M.restrict c).sat a A := by
  cases h with
  | refl => refine universal t c (.eq _ _) ?_ a; intro b; rfl
  | subst B p =>
    refine universal t c (QF.imp (.and (.eq _ _) ((lit p).sub _)) ((lit p).sub _)) ?_ a
    intro b
    simp only [sat_imp,Str.sat,sat_plug,val_x]
    rintro ⟨e,q⟩
    rwa [← e]
  | succ_ne =>
    refine universal t c (.ne _ _) ?_ a; intro b; exact Nat.succ_ne_zero (b 0)
  | succ_inj =>
    refine universal t c (QF.imp (.eq _ _) (.eq _ _)) ?_ a
    intro b; rw [sat_imp]
    exact Nat.succ.inj
  | proj i => refine universal t c (.eq _ _) ?_ a; intro b; rfl
  | comp f u => refine universal t c (.eq _ _) ?_ a; intro b; rfl
  | prec_zero g h =>
    refine universal t c (.eq _ _) ?_ a
    intro b
    rw [Str.sat,Str.val,tuple,val_zero,Str.val]
    simp only [standard,Str.zero,Sym.ev,Fin.tail_cons,Fin.cons_zero,loop]
  | prec_succ g h =>
    refine universal t c (.eq _ _) ?_ a
    intro b
    simp only [Str.sat,Str.val,tuple,val_succ]
    simp only [standard,Str.succ,Sym.ev,Fin.tail_cons,Fin.cons_zero,loop]
  | ind B => exact ind_axiom _ ih B a

theorem model (t : M.Arithmetic) (c : M.Closed S) (ih : Induction (M.restrict c)) :
    (M.restrict c).ModelPA := by
  rintro _ ⟨n,A,h,rfl⟩
  exact (sat_close _ _).mpr (axes t c ih h)

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Axioms
