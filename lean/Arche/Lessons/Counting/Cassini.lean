import Mathlib

namespace Arche.Lessons.Counting.Cassini
open Nat
def M : Matrix (Fin 2) (Fin 2) ℤ := !![1,1;1,0]

lemma rows (n : ℕ) : M^(n+1) =
    !![(fib (n+2) : ℤ), fib (n+1); fib (n+1), fib n] := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [pow_succ, ih, fib_add_two (n := n+1), fib_add_two (n := n)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def identityAt (n : ℕ) : Prop :=
  (fib (n+1) : ℤ) * fib (n-1) - (fib n : ℤ)^2 = (-1 : ℤ)^n

/-- comb.count.cassini.proof-by-determinants. Take determinants of the power. -/
theorem determinants (n : ℕ) (h : 1 ≤ n) : identityAt n := by
  obtain _|k := n
  · omega
  have e := Matrix.det_pow M (k+1)
  rw [rows, Matrix.det_fin_two, show M.det = -1 by simp [M, Matrix.det_fin_two]] at e
  simpa [identityAt, sq] using e

-- Scan the pair from the right. At the final boundary one strip ends
-- and the other has a domino across it. Either both have a cut one
-- cell earlier, or the opposite strip has a domino across that cut.
-- A simultaneous cut leaves two arbitrary prefixes of lengths k+1,k.
def prefixes (k : ℕ) := Fin (fib (k+2)) × Fin (fib (k+1))

-- The tag is true for P. One forced step reverses the tag.
def Cut : ℕ → Bool → Type
  | 0, _ => Empty
  | k+1, p => prefixes k ⊕ Cut k (!p)

def Bare : ℕ → Bool → Type
  | 0, p => if p then Unit else Empty
  | k+1, p => Bare k (!p)

instance cutFinite (n : ℕ) (p : Bool) : Finite (Cut n p) := by
  induction n generalizing p with
  | zero => simp only [Cut]; infer_instance
  | succ n ih => rw [Cut]; have := ih (!p); unfold prefixes; infer_instance

instance bareFinite (n : ℕ) (p : Bool) : Finite (Bare n p) := by
  induction n generalizing p with
  | zero => cases p <;> simp [Bare] <;> infer_instance
  | succ n ih => exact ih (!p)

-- Keep both prefixes at the last common cut. The forced suffix is
-- reconstructed with the other tag, interchanging the two ends.
def exchange : (n : ℕ) → (p : Bool) → Cut n p ≃ Cut n (!p)
  | 0, _ => Equiv.refl Empty
  | k+1, p => Equiv.sumCongr (Equiv.refl (prefixes k)) (exchange k (!p))

lemma forced (n : ℕ) : Nat.card (Bare n true) = (if Even n then 1 else 0) ∧
    Nat.card (Bare n false) = (if Even n then 0 else 1) := by
  induction n with
  | zero => simp [Bare]
  | succ n ih => simp [Bare, ih, Nat.even_add_one]; split <;> simp_all

noncomputable def total (n : ℕ) (p : Bool) := Nat.card (Cut n p) + Nat.card (Bare n p)

lemma peel (n : ℕ) (p : Bool) :
    total (n+1) p = fib (n+2)*fib (n+1) + total n (!p) := by
  simp only [total, Cut, Bare, prefixes, Nat.card_sum, Nat.card_prod, Nat.card_fin, add_assoc]

lemma sizes (n : ℕ) : total n true = fib (n+1)^2 ∧
    total n false = fib (n+2)*fib n := by
  induction n with
  | zero => simp [total, Cut, Bare]
  | succ n ih =>
    simp only [peel, Bool.not_true, Bool.not_false, ih, fib_add_two (n := n+1),
      fib_add_two (n := n)]
    constructor <;> ring

lemma difference (n : ℕ) :
    (fib (n+1) : ℤ)^2 - (fib (n+2) : ℤ)*fib n = (-1 : ℤ)^n := by
  have matchCount := Nat.card_congr (exchange n true)
  change Nat.card (Cut n true) = Nat.card (Cut n false) at matchCount
  have e : (total n true : ℤ) - total n false = (-1 : ℤ)^n := by
    unfold total
    rw [matchCount, (forced n).1, (forced n).2]
    split
    · rw [Even.neg_one_pow ‹_›]; omega
    · rw [(Nat.not_even_iff_odd.mp ‹_›).neg_one_pow]; omega
  simpa [(sizes n).1, (sizes n).2] using e

/-- comb.count.cassini.proof-by-tilings. Match at the last common cut
and count the forced alternating pairs. -/
theorem tilings (n : ℕ) (h : 1 ≤ n) : identityAt n := by
  obtain _|k := n
  · omega
  by_cases hk : k = 0
  · subst k; unfold identityAt; decide
  unfold identityAt
  rw [Nat.add_sub_cancel, pow_succ (-1 : ℤ) k]
  linarith [difference k]
end Arche.Lessons.Counting.Cassini
