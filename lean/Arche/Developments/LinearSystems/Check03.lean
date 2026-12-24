import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Check03

/-!
Certificate for the check `dev.lin.systems.how-many-solutions.check-03`.

The system `x + y + z = 0`, `y - z = 1`, `x + 2y = 1` over the field with `p` elements has exactly `p`
solutions, for every prime `p`. The proof is that of the explanation: the solutions are the triples
`(-2z - 1, z + 1, z)`, one for each `z`. For `p = 2, 3, 5` this gives the keyed numbers `2, 3, 5`.
-/

/-- The solutions `(x, y, z)` in a commutative ring. -/
abbrev Solutions (K : Type*) [CommRing K] :=
  {s : K × K × K // s.1 + s.2.1 + s.2.2 = 0 ∧ s.2.1 - s.2.2 = 1 ∧ s.1 + 2 * s.2.1 = 1}

/-- The equations say `x = -2z - 1` and `y = z + 1`. -/
theorem solved {K : Type*} [CommRing K] (x y z : K) :
    (x + y + z = 0 ∧ y - z = 1 ∧ x + 2 * y = 1) ↔ (x = -2 * z - 1 ∧ y = z + 1) := by
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨by linear_combination h1 - h2, by linear_combination h2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

/-- One solution for each `z`. -/
def byZ (K : Type*) [CommRing K] : Solutions K ≃ K where
  toFun s := s.val.2.2
  invFun z := ⟨(-2 * z - 1, z + 1, z), (solved _ _ _).mpr ⟨rfl, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨x, y, z⟩, h⟩
    obtain ⟨hx, hy⟩ := (solved x y z).mp h
    exact Subtype.ext (Prod.ext hx.symm (Prod.ext hy.symm rfl))
  right_inv _ := rfl

theorem count (p : ℕ) : Nat.card (Solutions (ZMod p)) = p := by
  rw [Nat.card_congr (byZ (ZMod p)), Nat.card_zmod]

/-- The whole check. -/
theorem certificate :
    -- the three rows
    Nat.card {s : ZMod 2 × ZMod 2 × ZMod 2 //
      s.1 + s.2.1 + s.2.2 = 0 ∧ s.2.1 - s.2.2 = 1 ∧ s.1 + 2 * s.2.1 = 1} = 2 ∧
    Nat.card {s : ZMod 3 × ZMod 3 × ZMod 3 //
      s.1 + s.2.1 + s.2.2 = 0 ∧ s.2.1 - s.2.2 = 1 ∧ s.1 + 2 * s.2.1 = 1} = 3 ∧
    Nat.card {s : ZMod 5 × ZMod 5 × ZMod 5 //
      s.1 + s.2.1 + s.2.2 = 0 ∧ s.2.1 - s.2.2 = 1 ∧ s.1 + 2 * s.2.1 = 1} = 5 ∧
    -- the explanation: every prime, and the solutions themselves
    (∀ p : ℕ, p.Prime →
      Nat.card {s : ZMod p × ZMod p × ZMod p //
        s.1 + s.2.1 + s.2.2 = 0 ∧ s.2.1 - s.2.2 = 1 ∧ s.1 + 2 * s.2.1 = 1} = p ∧
      ∀ x y z : ZMod p,
        (x + y + z = 0 ∧ y - z = 1 ∧ x + 2 * y = 1) ↔ (x = -2 * z - 1 ∧ y = z + 1)) ∧
    -- the two solutions for `p = 2`
    (∀ x y z : ZMod 2, (x + y + z = 0 ∧ y - z = 1 ∧ x + 2 * y = 1) ↔
      ((x, y, z) = (1, 1, 0) ∨ (x, y, z) = (1, 0, 1))) :=
  ⟨count 2, count 3, count 5, fun p _ => ⟨count p, solved⟩, by decide⟩

end Arche.Developments.LinearSystems.Check03
