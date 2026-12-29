import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Semantics
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

variable (M : Str X)

@[simp] lemma val_x (a : Vec X n) (i : Fin n) : M.val a (x_ i) = a i := rfl
@[simp] lemma val_zero (a : Vec X n) : M.val a .zero = M.zero := by
  change M.fn .zero _ = M.fn .zero _
  congr 1; exact Subsingleton.elim _ _
@[simp] lemma val_succ (a : Vec X n) (t : Term n) :
    M.val a t.succ = M.succ (M.val a t) := rfl

lemma val_bind (a : Vec X m) (σ : V n → Term m) (t : Term n) :
    M.val a (t.bind σ) = M.val (fun j => M.val a (σ (.inr j))) t := by
  induction t with
  | var x => rcases x with p|i
             · exact p.elim
             · rfl
  | app f u ih => simp only [Tm.bind,Str.val,ih]

lemma val_lift (a : Vec X m) (x : X) (σ : V n → Term m) :
    (fun j => M.val (Fin.snoc a x) (lift σ (.inr j))) =
      Fin.snoc (fun j => M.val a (σ (.inr j))) x := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [lift,Str.val]
  · simp [lift,val_bind,wk,Str.val]

lemma sat_sub (A : Form n) (σ : V n → Term m) (a : Vec X m) :
    M.sat a (A.sub σ) ↔ M.sat (fun j => M.val a (σ (.inr j))) A := by
  induction A generalizing m with
  | eq s t | ne s t => simp only [Fm.sub,Str.sat,val_bind]
  | and A B ih jh | or A B ih jh => simp only [Fm.sub,Str.sat,ih,jh]
  | all A ih | ex A ih => simp only [Fm.sub,Str.sat,ih,val_lift]

lemma sat_neg (A : Form n) (a : Vec X n) : M.sat a A.neg ↔ ¬ M.sat a A := by
  induction A with
  | eq s t | ne s t => simp [Fm.neg,Str.sat]
  | and A B ih jh | or A B ih jh => simp only [Fm.neg,Str.sat,ih,jh]; tauto
  | all A ih | ex A ih => simp [Fm.neg,Str.sat,ih]

lemma sat_imp (A B : Form n) (a : Vec X n) :
    M.sat a (A.imp B) ↔ (M.sat a A → M.sat a B) := by
  simp only [Fm.imp,Str.sat,sat_neg]; tauto

lemma sat_close (A : Form n) : M.trueIn A.close ↔ ∀ a, M.sat a A := by
  induction n with
  | zero =>
    constructor
    · intro h a
      rw [Subsingleton.elim a Fin.elim0]
      exact h
    · intro h; exact h _
  | succ n ih =>
    rw [Fm.close,ih]
    simp only [Str.sat]
    exact ⟨fun h a => by simpa only [Fin.snoc_init_self] using h (Fin.init a) (a (Fin.last n)),
      fun h _ _ => h _⟩

lemma transfer {M : Str X} (t : M.Arithmetic) {A : Form n}
    (h : ∀ a, standard.sat a A) (b : Vec X n) : M.sat b A :=
  (sat_close M A).mp (t _ ((sat_close standard A).mpr h)) b

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Semantics
