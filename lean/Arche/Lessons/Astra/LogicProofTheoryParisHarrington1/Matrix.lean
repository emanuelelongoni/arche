import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Facts

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Matrix
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Semantics

/-! Quantifier-free matrices and their interpretation on a closed set. -/

variable {M : Str X} {S : Set X}

inductive QF : {n : ℕ} → Form n → Prop
  | eq {n : ℕ} (s t : Term n) : QF (.eq s t)
  | ne {n : ℕ} (s t : Term n) : QF (.ne s t)
  | and {n : ℕ} {A B : Form n} : QF A → QF B → QF (.and A B)
  | or {n : ℕ} {A B : Form n} : QF A → QF B → QF (.or A B)

lemma QF.sub {A : Form n} (e : QF A) (σ : V n → Term m) : QF (A.sub σ) := by
  induction e with
  | eq => exact .eq _ _
  | ne => exact .ne _ _
  | and _ _ u v => exact .and u v
  | or _ _ u v => exact .or u v

lemma QF.neg {A : Form n} (e : QF A) : QF A.neg := by
  induction e with
  | eq => exact .ne _ _
  | ne => exact .eq _ _
  | and _ _ u v => exact .or u v
  | or _ _ u v => exact .and u v

lemma QF.imp {A B : Form n} (u : QF A) (v : QF B) : QF (A.imp B) := .or u.neg v

lemma lit {A : Form n} (h : A.IsLit) : QF A := by
  cases A <;> simp only [Fm.IsLit] at h
  · exact .eq _ _
  · exact .ne _ _

def up (a : Vec S n) : Vec X n := fun i => (a i).val

lemma up_snoc (a : Vec S n) (x : S) :
    up (Fin.snoc a x) = Fin.snoc (up a) x.val := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [up]

lemma term_eq (c : M.Closed S) (a : Vec S n) (u : Term n) :
    ((M.restrict c).val a u).val = M.val (up a) u := by
  induction u with
  | var x => rcases x with p|i
             · exact p.elim
             · rfl
  | app f v ih => exact congrArg (M.fn f) (funext ih)

lemma same (c : M.Closed S) (a : Vec S n) {A : Form n} (q : QF A) :
    (M.restrict c).sat a A ↔ M.sat (up a) A := by
  induction q with
  | eq => simp only [Str.sat,← Subtype.val_inj,term_eq]
  | ne => simp only [Str.sat,ne_eq,← Subtype.val_inj,term_eq]
  | and _ _ u v => exact and_congr u v
  | or _ _ u v => exact or_congr u v

/-- Step 2 for universal closures. -/
lemma universal (t : M.Arithmetic) (c : M.Closed S) {A : Form n} (q : QF A)
    (h : ∀ a, standard.sat a A) (a : Vec S n) : (M.restrict c).sat a A :=
  (same c a q).mpr (transfer t h (up a))

lemma sat_plug (M : Str X) (A : Form (n+1)) (ι : Fin n → Fin m)
    (u : Term m) (b : Vec X m) :
    M.sat b (A.sub (plug ι u)) ↔ M.sat (Fin.snoc (b ∘ ι) (M.val b u)) A := by
  rw [sat_sub]
  have e : (fun j => M.val b (plug ι u (.inr j))) = Fin.snoc (b ∘ ι) (M.val b u) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [plug]
  rw [e]

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Matrix
