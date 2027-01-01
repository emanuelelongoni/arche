import Mathlib

/-!
# Pairs of digits: the definitions

The words of P. Diaconis, X. Shao, K. Soundararajan, *Carries, group theory, and additive
combinatorics*, arXiv 1309.0434, sections 1.2 and 7, for groups written additively. The paper writes
`G` multiplicatively and takes a normal subgroup `H` of finite index.
-/

namespace Arche.Lessons.DigitPairs.Defs

open Set

variable {G : Type*} [AddGroup G]

/-- `X` is a choice of coset representatives for `H` in `G`: it contains exactly one element of
each coset `g + H`. -/
def IsReps (H : AddSubgroup G) (X : Set G) : Prop := ∀ g : G, ∃! x, x ∈ X ∧ -x + g ∈ H

/-- The pairs of digits without a carry. In the paper, "a (non-trivial) carry occurs for `x, y ∈ X`
exactly when `x · y` is not in `X`". -/
def noCarry (X : Set G) : Set (G × G) := {p | p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 + p.2 ∈ X}

/-- The paper's `C(X) = |{x, y ∈ X : xy ∈ X}| / |X|²`. -/
noncomputable def share (X : Set G) : ℝ := ((noCarry X).ncard : ℝ) / (X.ncard : ℝ) ^ 2

/-- The paper's `C(G, H)`: the best upper bound for `C(X)` over all choices `X` of coset
representatives for `H` in `G`. -/
noncomputable def best (H : AddSubgroup G) : ℝ := sSup {c | ∃ X : Set G, IsReps H X ∧ c = share X}

/-- `bℤ` in `ℤ`. -/
def multiples (b : ℕ) : AddSubgroup ℤ := AddSubgroup.zmultiples (b : ℤ)

/-- `bℤ × bℤ` in `ℤ × ℤ`. -/
def multiples₂ (b : ℕ) : AddSubgroup (ℤ × ℤ) := (multiples b).prod (multiples b)

/-- The quantity `x² + xy + y²`. -/
def size (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

/-- `X` consists of exactly one element of each class modulo `b`, one for which `x² + xy + y²`
is smallest, whichever is taken if there are several. -/
def IsHexagonal (b : ℕ) (X : Set (ℤ × ℤ)) : Prop :=
  IsReps (multiples₂ b) X ∧ ∀ p ∈ X, ∀ q, -p + q ∈ multiples₂ b → size p ≤ size q

/-- The point `(x, y)` lies in the hexagon. -/
def Hex (x y : ℝ) : Prop := |2 * x + y| ≤ 1 ∧ |x + 2 * y| ≤ 1 ∧ |x - y| ≤ 1

/-- The pairs of points of the hexagon whose sum lies in the hexagon. -/
def Pairs : Set (Fin 4 → ℝ) :=
  {p | Hex (p 0) (p 1) ∧ Hex (p 2) (p 3) ∧ Hex (p 0 + p 2) (p 1 + p 3)}

end Arche.Lessons.DigitPairs.Defs
