import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Facts

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Growth
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Represent Facts

def iter (k t : ℕ) : ℕ := (ack k)^[t] 1

lemma iter_zero (k : ℕ) : iter k 0 = 1 := rfl
lemma iter_succ (k t : ℕ) : iter k (t+1) = ack k (iter k t) :=
  Function.iterate_succ_apply' _ _ _

lemma ack_iter (k t : ℕ) : ack (k+1) t = iter k (t+1) := by
  induction t with
  | zero => rw [ack_succ_zero,iter_succ,iter_zero]
  | succ t ih => rw [ack_succ_succ,ih,iter_succ k (t+1)]

lemma iter_pr {k : ℕ} (p : Primrec (ack k)) : Primrec (iter k) :=
  Primrec.nat_iterate (h := fun _ => ack k) .id (.const 1) (p.comp .snd)

lemma ack_pr (k : ℕ) : Primrec (ack k) := by
  induction k with
  | zero => exact Primrec.succ.of_eq fun t => (ack_zero t).symm
  | succ k ih => exact ((iter_pr ih).comp Primrec.succ).of_eq fun t => (ack_iter k t).symm

def ackSym (k : ℕ) : Sym 1 := symbol ((ack_pr k).comp (proj_pr 0))
def iterSym (k : ℕ) : Sym 1 := symbol ((iter_pr (ack_pr k)).comp (proj_pr 0))

@[simp] lemma ev_ack (k x : ℕ) : (ackSym k).ev (fun _ => x) = ack k x := by
  rw [ackSym,symbol_ev]
@[simp] lemma ev_iter (k x : ℕ) : (iterSym k).ev (fun _ => x) = iter k x := by
  rw [iterSym,symbol_ev]

def A (M : Str X) (k : ℕ) (x : X) := M.fn (ackSym k) (fun _ => x)
def rho (M : Str X) (k : ℕ) (x : X) := M.fn (iterSym k) (fun _ => x)

variable {M : Str X}

lemma first (t : M.Arithmetic) (x : X) : A M 0 x = M.succ x := by
  exact (((var 0).unary (ackSym 0)).eq (var 0).succ).pass t
    (by intro a; rw [ev_ack,ack_zero]) ![x]

lemma up (t : M.Arithmetic) (k : ℕ) (x : X) : A M (k+1) x = rho M k (M.succ x) := by
  exact (((var 0).unary (ackSym (k+1))).eq ((var 0).succ.unary (iterSym k))).pass t
    (by intro a; rw [ev_ack,ev_iter,ack_iter]) ![x]

lemma base (t : M.Arithmetic) (k : ℕ) : rho M k M.zero = M.succ M.zero := by
  exact ((zero.unary (iterSym k)).eq zero.succ).pass t
    (by intro a; rw [ev_iter,iter_zero]) (Fin.elim0 : Vec X 0)

lemma rec_step (t : M.Arithmetic) (k : ℕ) (x : X) :
    rho M k (M.succ x) = A M k (rho M k x) := by
  exact (((var 0).succ.unary (iterSym k)).eq
    (((var 0).unary (iterSym k)).unary (ackSym k))).pass t
      (by intro a; rw [ev_iter,ev_ack,ev_iter,iter_succ]) ![x]

/-- Ackermann's domination theorem, transferred for each symbol separately.
The majorant argument may be any common bound on the inputs. -/
theorem bound [LinearOrder X] (t : M.Arithmetic) (o : Matches M) (f : Sym n) :
    ∃ k, ∀ (b : Vec X n) (x : X), (∀ i, b i ≤ x) → M.fn f b < A M k x := by
  obtain ⟨k,hk⟩ := Arche.Lessons.Undecidable.Ackermann.levels f.pr
  have v := rel_fin (M := M) (n := n+1) (k := n)
    (P := fun a i => ¬ a (Fin.last n) < a i.castSucc)
    (Q := fun b i => ¬ M.lt (b (Fin.last n)) (b i.castSucc))
    (fun i => ((var (Fin.last n)).lt (var i.castSucc)).neg)
  have f' := app (M := M) (n := n+1) (a := Fin.init) (b := Fin.init) f
    (fun i => var i.castSucc)
  have e := (v.imp (f'.lt ((var (Fin.last n)).unary (ackSym k)))).pass t (by
    intro a ha
    rw [ev_ack]
    exact hk _ _ (fun i => not_lt.mp (ha i)))
  refine ⟨k,fun b x h => ?_⟩
  specialize e (Fin.snoc b x)
  unfold Matches at o
  simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.init_snoc,o,not_lt] at e
  exact e h

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Growth
