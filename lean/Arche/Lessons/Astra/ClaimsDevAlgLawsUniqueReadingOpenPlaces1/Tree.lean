import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAlgLawsUniqueReadingOpenPlaces1.Tree

inductive Formula (α : Type*) where
  | num (a : α)
  | neg (x : Formula α)
  | plus (x y : Formula α)
  | times (x y : Formula α)

inductive Key where
  | neg | plus | times

variable {α : Type*}
open Formula

/-- Prefix order, with a separate letter for each number. -/
def word : Formula α → List (α ⊕ Key)
  | num a => [.inl a]
  | neg x => .inr .neg :: word x
  | plus x y => .inr .plus :: (word x ++ word y)
  | times x y => .inr .times :: (word x ++ word y)

/-- Whether some vertex occurs on a level, starting at level one. -/
def occupied : Formula α → ℕ → Prop
  | _, 0 => False
  | num _, n+1 => n = 0
  | neg x, n+1 => n = 0 ∨ occupied x n
  | plus x y, n+1 | times x y, n+1 => n = 0 ∨ occupied x n ∨ occupied y n

def eval (unary : ℕ → ℕ) (binary : ℕ → ℕ → ℕ) : Formula α → ℕ
  | num _ => 1
  | neg x => unary (eval unary binary x)
  | plus x y | times x y => binary (eval unary binary x) (eval unary binary y)

def levels := @eval α (· + 1) (fun a b => max a b + 1)

lemma level_iff (t : Formula α) (n : ℕ) :
    occupied t n ↔ 1 ≤ n ∧ n ≤ levels t := by
  induction t generalizing n with
  | num a => cases n <;> simp [occupied,levels,eval]
  | neg x ih =>
    cases n with
    | zero => simp [occupied]
    | succ n =>
      rw [occupied,ih]
      change _ ↔ 1 ≤ n+1 ∧ n+1 ≤ levels x + 1
      omega
  | plus x y hx hy | times x y hx hy =>
    cases n with
    | zero => simp [occupied]
    | succ n =>
      rw [occupied,hx,hy]
      change _ ↔ 1 ≤ n+1 ∧ n+1 ≤ max (levels x) (levels y) + 1
      omega

theorem certificate (t : Formula α) :
    eval (· + 1) (fun a b => a + b + 1) t = (word t).length ∧
    eval (· + 1) (fun a b => max a b + 1) t = Nat.card {n : ℕ // occupied t n} ∧
    eval id (· + ·) t = ((word t).filter Sum.isLeft).length := by
  refine ⟨?_,?_,?_⟩
  · induction t <;> simp_all [eval,word]
  · have h : {n : ℕ | occupied t n} = Set.Icc 1 (levels t) := by
      ext n
      exact level_iff t n
    change levels t = Nat.card ↥{n : ℕ | occupied t n}
    rw [h,Nat.card_eq_fintype_card]
    simp
  · induction t <;> simp_all [eval,word]
    rfl

example : let t := times (neg (num 2)) (plus (num 2) (num 3))
          eval (· + 1) (fun a b => a + b + 1) t = 6 ∧ levels t = 3 ∧
          eval id (· + ·) t = 3 := by decide

end Arche.Lessons.Astra.ClaimsDevAlgLawsUniqueReadingOpenPlaces1.Tree
