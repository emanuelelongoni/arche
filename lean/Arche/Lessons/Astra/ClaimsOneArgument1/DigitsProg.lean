import Mathlib
namespace Arche.Lessons.Astra.ClaimsOneArgument1.DigitsProg
open Primrec Encodable

abbrev Pair := ℕ × ℕ
abbrev Row := List ℕ × List ℕ
def row (n : ℕ) := (Encodable.decode (α := Row) (Nat.unpair n).1).getD ([],[])
def horner (r : Pair) (l : List ℕ) : Pair :=
  l.foldr (fun a p => (a * (r.2 * p.2) + r.1 * p.1, r.2 * p.2)) (0,1)
def cut (n k : ℕ) : Pair := (10*k+2,10^(n+1))
def selectDigit (r : Pair) (l : Row) :=
  let p := horner r l.1
  let q := horner r l.2
  if p.1*q.2 < q.1*p.2 then (1:ℕ) else 2
def nextDigit (n k : ℕ) := selectDigit (cut n k) (row n)
def pref : ℕ → ℕ := Nat.rec 0 (fun n k => 10*k + nextDigit n k)
def digit (n : ℕ) := nextDigit n (pref n)

lemma late (l : Row) (m : ℕ) : ∃ n ≥ m, row n = l :=
  ⟨Nat.pair (encode l) m,Nat.right_le_pair _ _,by unfold row; rw [Nat.unpair_pair]; exact congrArg (fun o : Option Row => o.getD ([],[])) (Encodable.encodek l)⟩

lemma pc : Primrec₂ horner := by
  have h : Primrec₂ (fun (x : Pair × List ℕ) (y : ℕ × Pair) =>
      (y.1 * (x.1.2 * y.2.2) + x.1.1 * y.2.1, x.1.2 * y.2.2)) := by
    have q := @Primrec.snd (Pair × List ℕ) (ℕ × Pair) _ _
    exact Primrec.to₂ (pair (nat_add.comp
      (nat_mul.comp (fst.comp q) (nat_mul.comp (snd.comp (fst.comp fst)) (snd.comp (snd.comp q))))
      (nat_mul.comp (fst.comp (fst.comp fst)) (fst.comp (snd.comp q))))
      (nat_mul.comp (snd.comp (fst.comp fst)) (snd.comp (snd.comp q))))
  exact Primrec.to₂ (list_foldr snd (const (0,1)) h)

lemma pd : Primrec digit := by
  have hr : Primrec row := option_getD.comp (Primrec.decode.comp (fst.comp unpair)) (const ([],[]))
  have pw : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hc : Primrec₂ cut := Primrec.to₂ (pair (nat_add.comp (nat_mul.comp (const 10) snd)
    (const 2)) (pw.comp (const 10) (Primrec.succ.comp fst)))
  have ch : Primrec₂ selectDigit := by
    have u : Primrec (fun p : Pair × Row => horner p.1 p.2.1) := pc.comp fst (fst.comp snd)
    have v : Primrec (fun p : Pair × Row => horner p.1 p.2.2) := pc.comp fst (snd.comp snd)
    exact Primrec.to₂ (Primrec.ite (nat_lt.comp
      (nat_mul.comp (fst.comp u) (snd.comp v))
      (nat_mul.comp (fst.comp v) (snd.comp u))) (const 1) (const 2))
  have nd : Primrec₂ nextDigit := Primrec.to₂ (ch.comp (hc.comp fst snd) (hr.comp fst))
  have pr : Primrec pref := nat_rec₁ 0 (Primrec.to₂
    (nat_add.comp (nat_mul.comp (const 10) snd) (nd.comp fst snd)))
  exact nd.comp .id pr
end Arche.Lessons.Astra.ClaimsOneArgument1.DigitsProg
