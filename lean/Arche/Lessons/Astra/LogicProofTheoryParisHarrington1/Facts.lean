import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Represent

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Facts
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Represent
variable {M : Str X}

/-- The order defined by the primitive recursive test is a strict total order. -/
theorem ordered (t : M.Arithmetic) : IsStrictTotalOrder X M.lt where
  irrefl x := ((var 0).lt (var 0)).neg.pass t (fun _ => lt_irrefl _) ![x]
  trans x y z := (((var 0).lt (var 1)).imp
    (((var 1).lt (var 2)).imp ((var 0).lt (var 2)))).pass t
      (fun _ a b => lt_trans a b) ![x,y,z]
  trichotomous x y := (((var 0).lt (var 1)).neg.imp
    (((var 1).lt (var 0)).neg.imp ((var 0).eq (var 1)))).pass t
      (fun _ a b => le_antisymm (not_lt.mp b) (not_lt.mp a)) ![x,y]

lemma previous (t : M.Arithmetic) (x : X) (p : x ≠ M.zero) : ∃ v, M.succ v = x := by
  have E := (((var 0).eq zero).neg.imp (((var (Fin.last 1)).succ.eq (var (0 : Fin 1).castSucc)).ex)).pass
    t (n := 1)
  have e : ∀ a : Vec ℕ 1, a 0 ≠ 0 → ∃ v : ℕ, v+1 = a 0 := by
    intro a ne
    exact ⟨a 0 - 1,by omega⟩
  simpa only [Fin.snoc_last,Fin.snoc_castSucc,Matrix.cons_val_zero] using E (by simpa only [Fin.snoc_last,Fin.snoc_castSucc] using e) ![x] p

lemma succ_ne (t : M.Arithmetic) (x : X) : M.succ x ≠ M.zero :=
  ((var 0).succ.eq zero).neg.pass t (fun _ => Nat.succ_ne_zero _) ![x]

lemma succ_inj (t : M.Arithmetic) (x y : X) : M.succ x = M.succ y → x = y :=
  (((var 0).succ.eq (var 1).succ).imp ((var 0).eq (var 1))).pass t
    (fun _ => Nat.succ.inj) ![x,y]

variable [LinearOrder X]

def Matches (M : Str X) := ∀ x y, M.lt x y ↔ x < y

lemma step (t : M.Arithmetic) (o : Matches M) (x : X) : x < M.succ x :=
  (o _ _).mp (((var 0).lt (var 0).succ).pass t (fun _ => Nat.lt_succ_self _) ![x])

lemma discrete (t : M.Arithmetic) (o : Matches M) {x y : X} (h : x < y) :
    M.succ x ≤ y := by
  have r := (((var 0).lt (var 1)).imp ((var 1).lt (var 0).succ).neg).pass
    t (fun _ a => not_lt.mpr a) ![x,y] ((o _ _).mpr h)
  exact le_of_not_gt fun q => r ((o _ _).mpr q)

lemma at_bottom (t : M.Arithmetic) (o : Matches M) (x : X) : M.zero ≤ x :=
  le_of_not_gt fun r => ((var 0).lt zero).neg.pass t
    (fun _ => Nat.not_lt_zero _) ![x] ((o _ _).mpr r)

def holds (M : Str X) (g : Sym (n+1)) (a : Vec X n) (x : X) :=
  M.fn g (Fin.cons x a) = M.zero

omit [LinearOrder X] in
lemma test (g : Sym (n+1)) {a : Vec ℕ k → Vec ℕ n} {b : Vec X k → Vec X n}
    {x : Vec ℕ k → ℕ} {y : Vec X k → X} (v : Expr M x y)
    (w : ∀ i, Expr M (fun u => a u i) (fun u => b u i)) :
    Rel M (fun u => holds standard g (a u) (x u)) (fun u => holds M g (b u) (y u)) := by
  refine (app (a := fun u => Fin.cons (x u) (a u))
    (b := fun u => Fin.cons (y u) (b u)) g ?_).eq zero
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact v
  · simp only [Fin.cons_succ]; exact w j

/-- Least numbers in M, transferred one formula at a time. -/
theorem least (t : M.Arithmetic) (o : Matches M) (g : Sym (n+1)) (a : Vec X n)
    (h : ∃ z, holds M g a z) :
    ∃ x, holds M g a x ∧ ∀ y, holds M g a y → x ≤ y := by
  classical
  have v := test (M := M) (k := n+1) (a := Fin.init) (b := Fin.init) g
    (var (Fin.last n)) (fun i => var i.castSucc)
  have w := test (M := M) (k := n+2) (a := fun u => Fin.init (Fin.init u))
    (b := fun u => Fin.init (Fin.init u)) g (var (Fin.last (n+1))) (fun i => var i.castSucc.castSucc)
  have r := v.ex.imp ((v.and ((w.imp
    ((var (Fin.last (n+1))).lt (var (Fin.last n).castSucc)).neg).all)).ex)
  simp only [Fin.init_snoc,Fin.snoc_last,Fin.snoc_castSucc] at r
  have m := r.pass t (by
    intro b hb
    exact ⟨Nat.find hb,Nat.find_spec hb,fun y hy => not_lt.mpr (Nat.find_min' hb hy)⟩) a h
  obtain ⟨x,hx,p⟩ := m
  exact ⟨x,hx,fun y hy => le_of_not_gt fun q => p y hy ((o _ _).mpr q)⟩

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Facts
