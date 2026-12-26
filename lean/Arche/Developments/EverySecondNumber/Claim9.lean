import Arche.Lessons.Padic.Squares

set_option autoImplicit false

namespace Arche.Developments.EverySecondNumber.Claim9

open Arche.Lessons.Padic PadicInt Polynomial

/-!
Certificate for the claim `m9` of `dev.nt.quadratic.formulas.every-second-number`: the exercise
"Every unit is reached".
-/

section
variable {p : ℕ} [Fact p.Prime]

/-- Keep `y` and solve for `x`: this works if `x` is not zero modulo `p`. -/
theorem solve_first (h2 : p ≠ 2) {a b c : ℤ_[p]} (ha : IsUnit a) {x y : ZMod p} (hx : x ≠ 0)
    (h : toZMod a * x ^ 2 + toZMod b * y ^ 2 = toZMod c) :
    ∃ x y : ℤ_[p], a * x ^ 2 + b * y ^ 2 = c := by
  obtain ⟨y, rfl⟩ : ∃ t : ℤ_[p], toZMod t = y := ⟨y.val, by simp⟩
  have red : toZMod (a * (c - b * y ^ 2)) = (toZMod a * x) ^ 2 := by
    simp only [map_mul, map_sub, map_pow]
    rw [← h]; ring
  have unit : IsUnit (a * (c - b * y ^ 2)) := by
    rw [Squares.unitRed, red]
    exact pow_ne_zero _ (mul_ne_zero ((Squares.unitRed a).mp ha) hx)
  obtain ⟨t, ht⟩ := (Squares.odd h2 _ unit).mpr (by rw [red, sq]; exact ⟨_, rfl⟩)
  obtain ⟨d, hd⟩ := ha.exists_right_inv
  refine ⟨d * t, y, ?_⟩
  linear_combination (-(a * d ^ 2)) * ht + (a * d + 1) * (c - b * y ^ 2) * hd

/-- The statement for units of the p-adic integers. -/
theorem units (h2 : p ≠ 2) {a b c : ℤ_[p]} (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) :
    ∃ x y : ℤ_[p], a * x ^ 2 + b * y ^ 2 = c := by
  have ha' := (Squares.unitRed a).mp ha
  have hb' := (Squares.unitRed b).mp hb
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic (R := ZMod p)
    (f := C (toZMod a) * X ^ 2 + C 0 * X + C 0)
    (g := C (toZMod b) * X ^ 2 + C 0 * X + C (-toZMod c))
    (degree_quadratic ha') (degree_quadratic hb')
    (by rw [ZMod.card]; exact (Fact.out : p.Prime).eq_two_or_odd.resolve_left h2)
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at h
  have h' : toZMod a * x ^ 2 + toZMod b * y ^ 2 = toZMod c := by linear_combination h
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      rintro rfl
      apply (Squares.unitRed c).mp hc
      rw [← h', hx]; ring
    obtain ⟨y, x, k⟩ := solve_first h2 hb (x := y) (y := x) hy ((add_comm _ _).trans h')
    exact ⟨x, y, (add_comm _ _).trans k⟩
  · exact solve_first h2 ha hx h'

end

/-- The claim `m9`. -/
theorem certificate (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (a b c : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hc : ¬ (p : ℤ) ∣ c) :
    ∃ x y : ℤ_[p], (a : ℤ_[p]) * x ^ 2 + b * y ^ 2 = c := by
  have unit (m : ℤ) (h : ¬ (p : ℤ) ∣ m) : IsUnit (m : ℤ_[p]) := by
    rw [Squares.unitRed, map_intCast]
    exact fun k => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp k)
  exact units h2 (unit a ha) (unit b hb) (unit c hc)

end Arche.Developments.EverySecondNumber.Claim9
