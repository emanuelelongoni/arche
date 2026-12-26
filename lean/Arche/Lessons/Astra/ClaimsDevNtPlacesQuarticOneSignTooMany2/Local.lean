import Arche.Lessons.Padic.Squares

namespace Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany2.Local

open Arche.Lessons.Padic.Squares

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private lemma reduce34 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hu : (34 : ZMod p) ≠ 0) :
    IsSquare (34 : ℚ_[p]) ↔ ∃ x : ZMod p, x^2 = 34 := by
  have red : PadicInt.toZMod (34 : ℤ_[p]) = 34 := map_natCast _ 34
  have coe : ((34 : ℤ_[p]) : ℚ_[p]) = 34 := PadicInt.coe_natCast 34
  have u : IsUnit (34 : ℤ_[p]) := (unitRed _).mpr (by rw [red]; exact hu)
  have e := (integralSquare _ u).trans (odd hp _ u)
  simpa only [red, coe, isSquare_iff_exists_sq, eq_comm] using e

theorem whereThirtyFour :
    IsSquare (34 : ℚ_[3]) ∧ IsSquare (34 : ℚ_[5]) ∧ ¬ IsSquare (34 : ℚ_[7]) ∧
    IsSquare (34 : ℚ_[11]) ∧ ¬ IsSquare (34 : ℚ_[13]) ∧
    (34 : ZMod 3) = 1 ∧ (34 : ZMod 5) = 4 ∧ (34 : ZMod 7) = 6 ∧
    (34 : ZMod 11) = 1 ∧ (34 : ZMod 13) = 8 ∧
    (∀ y : ZMod 7, y ≠ 0 → ((∃ x, x^2 = y) ↔ y = 1 ∨ y = 2 ∨ y = 4)) ∧
    (∀ y : ZMod 13, y ≠ 0 → ((∃ x, x^2 = y) ↔
      y = 1 ∨ y = 3 ∨ y = 4 ∨ y = 9 ∨ y = 10 ∨ y = 12)) := by
  rw [reduce34 3 (by decide) (by decide), reduce34 5 (by decide) (by decide),
    reduce34 7 (by decide) (by decide), reduce34 11 (by decide) (by decide),
    reduce34 13 (by decide) (by decide)]
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany2.Local
