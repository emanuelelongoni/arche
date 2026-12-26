import Mathlib.Data.ZMod.Basic

namespace Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany2.Residues

/-- A residue is possible if it actually occurs for integer witnesses. -/
def Possible (r : ZMod 17) : Prop :=
  ∃ x y : ℤ, ¬ 17 ∣ x ∧ ¬ 17 ∣ y ∧ 2 * y^2 ≡ x^4 [ZMOD 17] ∧ (y : ZMod 17) = r

private theorem reduce (r : ZMod 17) :
    Possible r ↔ r ≠ 0 ∧ ∃ x : ZMod 17, x ≠ 0 ∧ 2 * r^2 = x^4 := by
  have nz (x : ℤ) : (¬ 17 ∣ x) ↔ (x : ZMod 17) ≠ 0 :=
    not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd x 17).symm
  have eq (x y : ℤ) : 2 * y^2 ≡ x^4 [ZMOD 17] ↔ 2 * (y : ZMod 17)^2 = (x : ZMod 17)^4 := by
    have e := (ZMod.intCast_eq_intCast_iff (2*y^2) (x^4) 17).symm
    rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat] at e
    exact e
  constructor
  · rintro ⟨x,y,hx,hy,h,rfl⟩
    exact ⟨(nz y).mp hy, x, (nz x).mp hx, (eq x y).mp h⟩
  · rintro ⟨hr,x,hx,h⟩
    refine ⟨x.val,r.val,(nz _).mpr ?_,(nz _).mpr ?_,(eq _ _).mpr ?_,?_⟩ <;>
      simp [hx,hr,h]

/-- The nonzero fourth powers, the table of twice the square in option order,
the three accepted choices, and the complete list and nonsquare test. -/
theorem possible_y :
    (∀ a : ZMod 17, (∃ x : ZMod 17, x ≠ 0 ∧ x^4 = a) ↔
      a = 1 ∨ a = 4 ∨ a = 13 ∨ a = 16) ∧
    ([1,3,4,6,10,8] : List (ZMod 17)).map (fun r => 2 * r^2) = [2,1,15,4,13,9] ∧
    (¬ Possible 1 ∧ Possible 3 ∧ ¬ Possible 4 ∧ Possible 6 ∧ Possible 10 ∧ ¬ Possible 8) ∧
    (∀ r : ZMod 17, Possible r ↔ r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = -3 ∨ r = -5 ∨ r = -6 ∨ r = -7) ∧
    (∀ r : ZMod 17, Possible r ↔ ¬ IsSquare r) := by
  simp only [reduce, IsSquare]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide

end Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany2.Residues
