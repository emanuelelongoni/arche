import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Closure

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Coding
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Represent Primitive Facts

/-! Pair the last entry with the code of the preceding entries. -/

def ps : Sym 2 := symbol (Primrec₂.natPair.comp (proj_pr 0) (proj_pr 1))
def ls : Sym 1 := symbol (Primrec.fst.comp (Primrec.unpair.comp (proj_pr 0)))
def rs : Sym 1 := symbol (Primrec.snd.comp (Primrec.unpair.comp (proj_pr 0)))

def pair (M : Str X) (x y : X) := M.fn ps ![x,y]
def left (M : Str X) (z : X) := M.fn ls (fun _ => z)
def right (M : Str X) (z : X) := M.fn rs (fun _ => z)

lemma ev_pair (x y : ℕ) : ps.ev ![x,y] = Nat.pair x y := by rw [ps,symbol_ev]; rfl
lemma ev_left (x : ℕ) : ls.ev (fun _ => x) = (Nat.unpair x).1 := by rw [ls,symbol_ev]
lemma ev_right (x : ℕ) : rs.ev (fun _ => x) = (Nat.unpair x).2 := by rw [rs,symbol_ev]

def code (M : Str X) : {n : ℕ} → Vec X n → X
  | 0, _ => M.zero
  | n+1, a => pair M (a (Fin.last n)) (code M (Fin.init a))

variable {M : Str X} {S : Set X}

lemma code_snoc (M : Str X) (a : Vec X n) (x : X) :
    code M (Fin.snoc a x) = pair M x (code M a) := by
  rw [code,Fin.init_snoc,Fin.snoc_last]

lemma left_pair (t : M.Arithmetic) (x y : X) : left M (pair M x y) = x := by
  exact ((((var 0).binary ps (var 1)).unary ls).eq (var 0)).pass t
    (by intro a; rw [ev_left,ev_pair,Nat.unpair_pair]) ![x,y]

lemma right_pair (t : M.Arithmetic) (x y : X) : right M (pair M x y) = y := by
  exact ((((var 0).binary ps (var 1)).unary rs).eq (var 1)).pass t
    (by intro a; rw [ev_right,ev_pair,Nat.unpair_pair]) ![x,y]

lemma pair_strict [LinearOrder X] (t : M.Arithmetic) (o : Matches M) (y : X) :
    StrictMono (fun x => pair M x y) := by
  intro a b h
  exact (o _ _).mp ((((var 0).lt (var 1)).imp
    (((var 0).binary ps (var 2)).lt ((var 1).binary ps (var 2)))).pass
      t (by intro x e; rw [ev_pair,ev_pair]; exact Nat.pair_lt_pair_left _ e)
      ![a,b,y] ((o _ _).mpr h))

lemma pair_mem (c : M.Closed S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    pair M x y ∈ S := by
  refine c ps ![x,y] ?_
  intro i; fin_cases i
  · exact hx
  · exact hy

lemma code_mem (c : M.Closed S) (a : Vec X n) (h : ∀ i, a i ∈ S) : code M a ∈ S := by
  induction n with
  | zero => exact c .zero Fin.elim0 (fun i => i.elim0)
  | succ n ih => exact pair_mem c (h _) (ih _ (fun i => h i.castSucc))

def read (M : Str X) : (n : ℕ) → X → Vec X n
  | 0, _ => Fin.elim0
  | n+1, z => Fin.snoc (read M n (right M z)) (left M z)

lemma read_code (t : M.Arithmetic) (a : Vec X n) : read M n (code M a) = a := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih => rw [code,read,left_pair t,right_pair t,ih,Fin.snoc_init_self]

lemma decoded {p : Vec ℕ k → ℕ} {q : Vec X k → X} (e : Expr M p q) (j : Fin n) :
    Expr M (fun a => read standard n (p a) j) (fun b => read M n (q b) j) := by
  induction n generalizing p q with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [read,Fin.snoc_last]; exact e.unary ls
    · simp only [read,Fin.snoc_castSucc]; exact ih (e.unary rs) i

lemma term (M : Str X) (u : Term n) :
    Expr M (fun a : Vec ℕ 1 => standard.val (read standard n (a 0)) u)
      (fun b => M.val (read M n (b 0)) u) := by
  induction u with
  | var x => rcases x with p|i
             · exact p.elim
             · exact decoded (var 0) i
  | app f v ih =>
    exact app (a := fun a j => standard.val (read standard n (a 0)) (v j))
      (b := fun b j => M.val (read M n (b 0)) (v j)) f ih

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Coding
