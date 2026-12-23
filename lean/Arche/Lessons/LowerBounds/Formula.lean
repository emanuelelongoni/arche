import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# De Morgan formulas

The definitions of `logic.lower-bounds.de-morgan`: formulas for the variables `x 0, …, x (n - 1)`
with their size and depth, and the negation of a formula.
-/

namespace Arche.Lessons.LowerBounds.Formula

/-- A formula for `n` variables. The literal `lit i true` is `x i`, and `lit i false` is its
negation. -/
inductive Form (n : ℕ) : Type
  | lit (i : Fin n) (b : Bool) : Form n
  | and (φ ψ : Form n) : Form n
  | or (φ ψ : Form n) : Form n

namespace Form

variable {n k : ℕ}

/-- The function that the formula defines. -/
@[simp] def eval : Form n → (Fin n → Bool) → Bool
  | lit i b, x => if b then x i else !x i
  | and φ ψ, x => φ.eval x && ψ.eval x
  | or φ ψ, x => φ.eval x || ψ.eval x

/-- The number of literals, counted with repetitions. -/
@[simp] def size : Form n → ℕ
  | lit _ _ => 1
  | and φ ψ => φ.size + ψ.size
  | or φ ψ => φ.size + ψ.size

/-- The depth. A literal has the depth `0`. -/
@[simp] def depth : Form n → ℕ
  | lit _ _ => 0
  | and φ ψ => max φ.depth ψ.depth + 1
  | or φ ψ => max φ.depth ψ.depth + 1

/-- The formula contains no negated variable. -/
@[simp] def IsMonotone : Form n → Prop
  | lit _ b => b = true
  | and φ ψ => φ.IsMonotone ∧ ψ.IsMonotone
  | or φ ψ => φ.IsMonotone ∧ ψ.IsMonotone

/-- The formula defines the function `f`. -/
def Computes (φ : Form n) (f : (Fin n → Bool) → Bool) : Prop := ∀ x, φ.eval x = f x

/-- A formula of the depth `c` has a size of at most `2 ^ c`. -/
theorem size_le (φ : Form n) : φ.size ≤ 2 ^ φ.depth := by
  induction φ with
  | lit i b => simp
  | and φ ψ h1 h2 =>
    have h3 := Nat.pow_le_pow_right two_pos (le_max_left φ.depth ψ.depth)
    have h4 := Nat.pow_le_pow_right two_pos (le_max_right φ.depth ψ.depth)
    simp only [size, depth, pow_succ]
    omega
  | or φ ψ h1 h2 =>
    have h3 := Nat.pow_le_pow_right two_pos (le_max_left φ.depth ψ.depth)
    have h4 := Nat.pow_le_pow_right two_pos (le_max_right φ.depth ψ.depth)
    simp only [size, depth, pow_succ]
    omega

/-- The negation, moved to the variables. -/
@[simp] def neg : Form n → Form n
  | lit i b => lit i (!b)
  | and φ ψ => or φ.neg ψ.neg
  | or φ ψ => and φ.neg ψ.neg

@[simp] theorem eval_neg (φ : Form n) (x : Fin n → Bool) : φ.neg.eval x = !φ.eval x := by
  induction φ with
  | lit i b => cases b <;> simp
  | and φ ψ h1 h2 => simp [h1, h2]
  | or φ ψ h1 h2 => simp [h1, h2]

@[simp] theorem size_neg (φ : Form n) : φ.neg.size = φ.size := by
  induction φ with
  | lit i b => rfl
  | and φ ψ h1 h2 => simp [h1, h2]
  | or φ ψ h1 h2 => simp [h1, h2]

@[simp] theorem depth_neg (φ : Form n) : φ.neg.depth = φ.depth := by
  induction φ with
  | lit i b => rfl
  | and φ ψ h1 h2 => simp [h1, h2]
  | or φ ψ h1 h2 => simp [h1, h2]

/-- The same formula with other names for the variables. -/
@[simp] def rename (g : Fin n → Fin k) : Form n → Form k
  | lit i b => lit (g i) b
  | and φ ψ => and (φ.rename g) (ψ.rename g)
  | or φ ψ => or (φ.rename g) (ψ.rename g)

@[simp] theorem eval_rename (g : Fin n → Fin k) (φ : Form n) (x : Fin k → Bool) :
    (φ.rename g).eval x = φ.eval (x ∘ g) := by
  induction φ with
  | lit i b => rfl
  | and φ ψ h1 h2 => simp [h1, h2]
  | or φ ψ h1 h2 => simp [h1, h2]

@[simp] theorem size_rename (g : Fin n → Fin k) (φ : Form n) : (φ.rename g).size = φ.size := by
  induction φ with
  | lit i b => rfl
  | and φ ψ h1 h2 => simp [h1, h2]
  | or φ ψ h1 h2 => simp [h1, h2]

end Form

end Arche.Lessons.LowerBounds.Formula
