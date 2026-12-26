import Arche.Lessons.QuadraticForms.Formulas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.EverySecondNumber

/-!
Certificates for the drills of
`library/drills/dev.nt.quadratic.formulas.every-second-number.yaml`.

The symbol `(a, b)` is `hilb a b` from the certificate of `nt.quadratic.symbol`: it is `1` if
`z² = ax² + by²` has a solution other than `(0, 0, 0)` in the field, and `-1` if not. `Solvable a b`
says that there is such a solution.
-/

open Arche.Lessons.QuadraticForms Shared OddPrimes TwoAdic PadicInt

/-- A number of `ℤ_p` is divisible by `p` exactly if its remainder modulo `p` is zero. -/
theorem dvd_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ toZMod x = 0 :=
  (Arche.Lessons.Padic.Hensel.red x).symm

/-- If in every solution in `3`-adic integers `3` divides all three numbers, then the equation has
only the solution zero in the `3`-adic numbers. -/
theorem only_zero {a b : ℤ}
    (h : ∀ x y z : ℤ_[3], z ^ 2 = a * x ^ 2 + b * y ^ 2 → 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z)
    (x y z : ℚ_[3]) (e : z ^ 2 = a * x ^ 2 + b * y ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_contra n
  obtain ⟨x', y', z', un, e'⟩ := primitive (a := (a : ℚ_[3])) (b := (b : ℚ_[3]))
    ⟨x, y, z, by simpa only [ne_eq, Prod.mk.injEq] using n, e⟩
  obtain ⟨hx, hy, hz⟩ := h x' y' z' (by apply PadicInt.coe_inj.mp; push_cast; exact e')
  have no {t : ℤ_[3]} (d : 3 ∣ t) : ¬ IsUnit t := notUnit.mpr (by exact_mod_cast d)
  exact un.elim (no hx) (·.elim (no hy) (no hz))

/-- In `z² = 5x² + 6y²` over the `3`-adic integers, `3` divides all three numbers. -/
theorem five_six (x y z : ℤ_[3]) (e : z ^ 2 = 5 * x ^ 2 + 6 * y ^ 2) :
    3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z := by
  have m (t : ℤ_[3]) : 3 ∣ t ↔ toZMod t = 0 := by exact_mod_cast dvd_iff t
  have r := congrArg toZMod e
  simp only [map_add, map_mul, map_pow, map_ofNat] at r
  obtain ⟨hx, hz⟩ := (by decide : ∀ a b c : ZMod 3, c ^ 2 = 5 * a ^ 2 + 6 * b ^ 2 → a = 0 ∧ c = 0)
    _ _ _ r
  refine ⟨(m x).mpr hx, ?_, (m z).mpr hz⟩
  obtain ⟨s, rfl⟩ := (m x).mpr hx
  obtain ⟨t, rfl⟩ := (m z).mpr hz
  have q : 3 * t ^ 2 = 15 * s ^ 2 + 2 * y ^ 2 :=
    mul_left_cancel₀ (by norm_num : (3 : ℤ_[3]) ≠ 0) (by linear_combination e)
  have r := congrArg toZMod q
  simp only [map_add, map_mul, map_pow, map_ofNat] at r
  exact (m y).mpr ((by decide : ∀ a b c : ZMod 3, 3 * c ^ 2 = 15 * a ^ 2 + 2 * b ^ 2 → b = 0) _ _ _ r)

/-- In `z² = 3x² + 3y²` over the `3`-adic integers, `3` divides `z`, then `x² + y²`, and so all
three numbers. -/
theorem three_three (x y z : ℤ_[3]) (e : z ^ 2 = 3 * x ^ 2 + 3 * y ^ 2) :
    3 ∣ z ∧ 3 ∣ x ^ 2 + y ^ 2 ∧ 3 ∣ x ∧ 3 ∣ y := by
  have m (t : ℤ_[3]) : 3 ∣ t ↔ toZMod t = 0 := by exact_mod_cast dvd_iff t
  have r := congrArg toZMod e
  simp only [map_add, map_mul, map_pow, map_ofNat] at r
  have hz := (m z).mpr
    ((by decide : ∀ a b c : ZMod 3, c ^ 2 = 3 * a ^ 2 + 3 * b ^ 2 → c = 0) _ _ _ r)
  obtain ⟨t, rfl⟩ := hz
  have q : x ^ 2 + y ^ 2 = 3 * t ^ 2 :=
    mul_left_cancel₀ (by norm_num : (3 : ℤ_[3]) ≠ 0) (by linear_combination -e)
  have r := congrArg toZMod q
  simp only [map_add, map_mul, map_pow, map_ofNat] at r
  obtain ⟨hx, hy⟩ := (by decide : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 = 3 * c ^ 2 → a = 0 ∧ b = 0)
    _ _ _ r
  exact ⟨dvd_mul_right _ _, ⟨t ^ 2, q⟩, (m x).mpr hx, (m y).mpr hy⟩

/-- `.../only-zero-at-three`: `z² = 5x² + 6y²` and `z² = 3x² + 3y²` have only the solution zero in
the `3`-adic numbers, and the three other equations have another one, that of `z² = 2x² + 5y²` with
`x = y = 1`. For the first two, `3` divides all three numbers in every solution in `3`-adic integers,
in the steps of the explanation. If a coefficient is a square, there is always a solution other than
zero. -/
theorem only_zero_at_three :
    (∃ x y z : ℚ_[3], (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = x ^ 2 + 3 * y ^ 2) ∧
    (∀ x y z : ℚ_[3], z ^ 2 = 5 * x ^ 2 + 6 * y ^ 2 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ x y z : ℚ_[3], z ^ 2 = 3 * x ^ 2 + 3 * y ^ 2 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∃ x y z : ℚ_[3], (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = 2 * x ^ 2 + 5 * y ^ 2) ∧
    (∃ x y z : ℚ_[3], (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = 2 * x ^ 2 + 9 * y ^ 2) ∧
    (∀ x y z : ℤ_[3], z ^ 2 = 5 * x ^ 2 + 6 * y ^ 2 →
      toZMod z ^ 2 = 2 * toZMod x ^ 2 ∧ 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) ∧
    (∀ x y z : ℤ_[3], z ^ 2 = 3 * x ^ 2 + 3 * y ^ 2 →
      3 ∣ z ∧ 3 ∣ x ^ 2 + y ^ 2 ∧ 3 ∣ x ∧ 3 ∣ y) ∧
    (1 : ZMod 3) = 2 * 1 + 5 * 1 ∧ (∃ z : ℤ_[3], z ^ 2 = 2 * 1 ^ 2 + 5 * 1 ^ 2) ∧
    (∀ a b : ℚ_[3], IsSquare a ∨ IsSquare b →
      ∃ x y z : ℚ_[3], (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2) := by
  obtain ⟨c, hc⟩ : ∃ z : ℤ_[3], z ^ 2 = 2 * 1 ^ 2 + 5 * 1 ^ 2 := by
    have r : toZMod (7 : ℤ_[3]) = 1 := by rw [map_ofNat]; decide
    obtain ⟨c, hc⟩ := (Arche.Lessons.Padic.Squares.odd (p := 3) (by decide) 7
      ((Arche.Lessons.Padic.Squares.unitRed _).mpr (by rw [r]; decide))).mpr
      (by rw [r]; exact IsSquare.one)
    exact ⟨c, by linear_combination -hc⟩
  refine ⟨⟨1, 0, 1, by simp, by ring⟩, ?_, ?_, ⟨1, 1, c, by simp, congrArg ((↑) : ℤ_[3] → ℚ_[3]) hc⟩,
    ⟨0, 1, 3, by simp, by ring⟩, fun x y z e => ⟨?_, five_six x y z e⟩, three_three, by decide,
    ⟨c, hc⟩, ?_⟩
  · exact_mod_cast only_zero (a := 5) (b := 6) (by exact_mod_cast five_six)
  · exact_mod_cast only_zero (a := 3) (b := 3) fun x y z e =>
      have h := three_three x y z (by exact_mod_cast e)
      ⟨h.2.2.1, h.2.2.2, h.1⟩
  · have r := congrArg toZMod e
    simp only [map_add, map_mul, map_pow, map_ofNat] at r
    exact (by decide : ∀ a b c : ZMod 3, c ^ 2 = 5 * a ^ 2 + 6 * b ^ 2 → c ^ 2 = 2 * a ^ 2) _ _ _ r
  · rintro a b (h | h)
    · exact hilb_one.mp (ofSquareLeft b h)
    · exact hilb_one.mp (ofSquare a h)

section Products

variable {p : ℕ} [Fact p.Prime]

/-- The symbol respects products in the second argument. -/
theorem mul_right {a b c : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hilb a (b * c) = hilb a b * hilb a c := by
  rw [swap, Formulas.padicMul hb hc ha, swap b, swap c]

end Products

/-- `.../products-of-two`: for every prime `p` and all `a, b, c, d` other than `0` in `ℚ_p` with
`(a, b) = (a, c) = -1` and `(a, d) = 1`, the five symbols are `1`, `-1`, `1`, `1`, `-1`. The facts of
the explanation: the symbol respects products, a square factor changes nothing, `b/c` is `bc` divided
by `c²`, and `(a, -a) = 1`. Such numbers exist for every `a` that is not a square. -/
theorem products_of_two (p : ℕ) [Fact p.Prime] :
    (∀ a b c d : ℚ_[p], a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      hilb a b = -1 → hilb a c = -1 → hilb a d = 1 →
        hilb a (b * c) = 1 ∧ hilb a (b * d) = -1 ∧ hilb a (b / c) = 1 ∧
        hilb a (b * c * d) = 1 ∧ hilb a (-a * b) = -1) ∧
    (∀ a b c : ℚ_[p], a ≠ 0 → b ≠ 0 → c ≠ 0 →
      hilb a (b * c) = hilb a b * hilb a c ∧ hilb a (b * c ^ 2) = hilb a b ∧
      b / c = b * c / c ^ 2) ∧
    (∀ a : ℚ_[p], hilb a (-a) = 1 ∧ (0 : ℚ_[p]) ^ 2 = a * 1 ^ 2 + -a * 1 ^ 2) ∧
    (∀ a : ℚ_[p], a ≠ 0 → ¬ IsSquare a → ∃ b c d : ℚ_[p], b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      hilb a b = -1 ∧ hilb a c = -1 ∧ hilb a d = 1) := by
  refine ⟨fun a b c d ha hb hc hd ab ac ad => ?_, fun a b c ha hb hc =>
    ⟨mul_right ha hb hc, sqRight a b hc, by field_simp⟩, fun a => ⟨negSelf a, by ring⟩,
    fun a ha sq => ?_⟩
  · have bc : hilb a (b * c) = 1 := by rw [mul_right ha hb hc, ab, ac]; rfl
    refine ⟨bc, ?_, ?_, ?_, ?_⟩
    · rw [mul_right ha hb hd, ab, ad]; rfl
    · rw [← sqRight a (b / c) hc, show b / c * c ^ 2 = b * c by field_simp, bc]
    · rw [mul_right ha (mul_ne_zero hb hc) hd, bc, ad]; rfl
    · rw [mul_right ha (neg_ne_zero.mpr ha) hb, negSelf, ab]; rfl
  · obtain ⟨b, hb, h⟩ := Formulas.padicWitness ha sq
    exact ⟨b, b, 1, hb, hb, one_ne_zero, h, h, ofSquare a IsSquare.one⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- For an integer `n` that `7` does not divide, `(7, n) = 1` exactly if `n` is a square modulo `7`. -/
theorem seven_unit (n : ℤ) (h : (n : ZMod 7) ≠ 0) :
    hilb (7 : ℚ_[7]) n = 1 ↔ IsSquare (n : ZMod 7) := by
  have u : IsUnit (n : ℤ_[7]) :=
    (Arche.Lessons.Padic.Squares.unitRed _).mpr (by rwa [map_intCast])
  have e := primeUnit (p := 7) (by decide) u
  rw [PadicInt.coe_intCast] at e
  rw [show (7 : ℚ_[7]) = ((7 : ℕ) : ℚ_[7]) by norm_num, e, leg_one, map_intCast]

/-- `.../symbols-at-seven`: in `ℚ_7` the symbols `(7, -1)`, `(7, 2)`, `(7, 7)`, `(21, 14)` are
`-1`, `1`, `-1`, `1`. With the steps of the explanation: the squares modulo `7`, that they decide
`(7, n)`, and the products for `(7, 7)`, `(3, 14)`, `(7, 14)` and `(21, 14)`. -/
theorem symbols_at_seven :
    hilb (7 : ℚ_[7]) (-1) = -1 ∧ hilb (7 : ℚ_[7]) 2 = 1 ∧ hilb (7 : ℚ_[7]) 7 = -1 ∧
    hilb (21 : ℚ_[7]) 14 = 1 ∧
    (∀ x : ZMod 7, x ≠ 0 → (IsSquare x ↔ x = 1 ∨ x = 2 ∨ x = 4)) ∧
    (∀ n : ℤ, (n : ZMod 7) ≠ 0 → (hilb (7 : ℚ_[7]) n = 1 ↔ IsSquare (n : ZMod 7))) ∧
    (hilb (7 : ℚ_[7]) 7 = hilb (7 : ℚ_[7]) (-1) * hilb (7 : ℚ_[7]) (-7) ∧
      hilb (7 : ℚ_[7]) (-7) = 1) ∧
    (hilb (3 : ℚ_[7]) 14 = hilb (3 : ℚ_[7]) 7 * hilb (3 : ℚ_[7]) 2 ∧
      hilb (3 : ℚ_[7]) 7 = -1 ∧ hilb (3 : ℚ_[7]) 2 = 1 ∧ hilb (3 : ℚ_[7]) 14 = -1) ∧
    (hilb (7 : ℚ_[7]) 14 = hilb (7 : ℚ_[7]) 7 * hilb (7 : ℚ_[7]) 2 ∧
      hilb (7 : ℚ_[7]) 14 = -1) ∧
    hilb (21 : ℚ_[7]) 14 = hilb (3 : ℚ_[7]) 14 * hilb (7 : ℚ_[7]) 14 := by
  have a : hilb (7 : ℚ_[7]) (-1) = -1 := Int.units_ne_iff_eq_neg.mp fun h =>
    absurd ((seven_unit (-1) (by decide)).mp (by exact_mod_cast h)) (by decide)
  have b : hilb (7 : ℚ_[7]) 2 = 1 := by
    exact_mod_cast (seven_unit 2 (by decide)).mpr (by decide)
  have c : hilb (3 : ℚ_[7]) 7 = -1 := by
    rw [swap]
    exact Int.units_ne_iff_eq_neg.mp fun h =>
      absurd ((seven_unit 3 (by decide)).mp (by exact_mod_cast h)) (by decide)
  have unit (n : ℤ) (h : (n : ZMod 7) ≠ 0) : IsUnit (n : ℤ_[7]) :=
    (Arche.Lessons.Padic.Squares.unitRed _).mpr (by rwa [map_intCast])
  have d : hilb (3 : ℚ_[7]) 2 = 1 := by
    exact_mod_cast units (p := 7) (by decide) (unit 3 (by decide)) (unit 2 (by decide))
  have n7 : (7 : ℚ_[7]) ≠ 0 := by norm_num
  have n3 : (3 : ℚ_[7]) ≠ 0 := by norm_num
  have n2 : (2 : ℚ_[7]) ≠ 0 := by norm_num
  have s : hilb (7 : ℚ_[7]) (-7) = 1 := negSelf 7
  have e : hilb (7 : ℚ_[7]) 7 = hilb (7 : ℚ_[7]) (-1) * hilb (7 : ℚ_[7]) (-7) := by
    rw [← mul_right n7 (by norm_num) (by norm_num)]; norm_num
  have e' : hilb (7 : ℚ_[7]) 7 = -1 := by rw [e, a, s]; rfl
  have f : hilb (3 : ℚ_[7]) 14 = hilb (3 : ℚ_[7]) 7 * hilb (3 : ℚ_[7]) 2 := by
    rw [← mul_right n3 n7 n2]; norm_num
  have f' : hilb (3 : ℚ_[7]) 14 = -1 := by rw [f, c, d]; rfl
  have g : hilb (7 : ℚ_[7]) 14 = hilb (7 : ℚ_[7]) 7 * hilb (7 : ℚ_[7]) 2 := by
    rw [← mul_right n7 n7 n2]; norm_num
  have g' : hilb (7 : ℚ_[7]) 14 = -1 := by rw [g, e', b]; rfl
  have k : hilb (21 : ℚ_[7]) 14 = hilb (3 : ℚ_[7]) 14 * hilb (7 : ℚ_[7]) 14 := by
    rw [← Formulas.padicMul n3 n7 (by norm_num)]; norm_num
  exact ⟨a, b, e', by rw [k, f', g']; rfl, by decide, seven_unit, ⟨e, s⟩, ⟨f, c, d, f'⟩, ⟨g, g'⟩, k⟩

/-- An integer that leaves the remainder `1` modulo `8` is a square in `ℚ_2`. -/
theorem square_at_two (n : ℤ) (h : n % 8 = 1) : IsSquare (n : ℚ_[2]) := by
  have e : r (n : ℤ_[2]) = 1 := by
    rw [r, map_intCast]
    exact ((ZMod.intCast_eq_intCast_iff n 1 8).mpr h).trans Int.cast_one
  obtain ⟨c, _, hc⟩ := root e
  exact ⟨c, by rw [← sq, hc, PadicInt.coe_intCast]⟩

/-- `.../symbols-at-two`: in `ℚ_2` the symbols `(3, 3)`, `(2, 3)` and `(-1, 3)` are `-1`, and
`(3, 5)` and `(5, 7)` are `1`. The facts given in the question hold: among `-1`, `2`, `5` only
`(-1, -1)` and `(2, 5)` are `-1`, and integers with the remainder `1` modulo `8` are squares. With the
steps of the explanation: `3` is `-5` and `7` is `-1` up to squares, and the products. -/
theorem symbols_at_two :
    (hilb (3 : ℚ_[2]) 3 = -1 ∧ hilb (3 : ℚ_[2]) 5 = 1 ∧ hilb (2 : ℚ_[2]) 3 = -1 ∧
      hilb (-1 : ℚ_[2]) 3 = -1 ∧ hilb (5 : ℚ_[2]) 7 = 1) ∧
    (hilb (-1 : ℚ_[2]) (-1) = -1 ∧ hilb (2 : ℚ_[2]) 5 = -1 ∧ hilb (-1 : ℚ_[2]) 2 = 1 ∧
      hilb (-1 : ℚ_[2]) 5 = 1 ∧ hilb (2 : ℚ_[2]) 2 = 1 ∧ hilb (5 : ℚ_[2]) 5 = 1) ∧
    (∀ n : ℤ, n % 8 = 1 → IsSquare (n : ℚ_[2])) ∧
    (IsSquare ((3 : ℚ_[2]) / -5) ∧ IsSquare ((7 : ℚ_[2]) / -1)) ∧
    hilb (3 : ℚ_[2]) 3 =
      hilb (-1 : ℚ_[2]) (-1) * hilb (-1 : ℚ_[2]) 5 ^ 2 * hilb (5 : ℚ_[2]) 5 ∧
    hilb (3 : ℚ_[2]) 5 = hilb (-1 : ℚ_[2]) 5 * hilb (5 : ℚ_[2]) 5 ∧
    hilb (2 : ℚ_[2]) 3 = hilb (2 : ℚ_[2]) (-1) * hilb (2 : ℚ_[2]) 5 ∧
    hilb (-1 : ℚ_[2]) 3 = hilb (-1 : ℚ_[2]) (-1) * hilb (-1 : ℚ_[2]) 5 ∧
    hilb (5 : ℚ_[2]) 7 = hilb (5 : ℚ_[2]) (-1) := by
  have r5 : r 5 = 5 := by rw [r, map_ofNat]
  have r1 : r (-1) = 7 := by rw [r, map_neg, map_one]; rfl
  have u5 : IsUnit (5 : ℤ_[2]) := rUnit.mpr (by rw [r5]; decide)
  have u1 : IsUnit (-1 : ℤ_[2]) := rUnit.mpr (by rw [r1]; decide)
  have a : hilb (-1 : ℚ_[2]) (-1) = -1 := by exact_mod_cast three (.inr r1) (.inr r1)
  have b : hilb (2 : ℚ_[2]) 5 = -1 := by
    have h := twoUnit u5
    rw [omegaVal, r5, ite_eq_right (by decide), zpow_one] at h
    exact_mod_cast h
  have c : hilb (-1 : ℚ_[2]) 2 = 1 := hilb_one.mpr ⟨1, 1, 1, by simp, by norm_num⟩
  have d : hilb (-1 : ℚ_[2]) 5 = 1 := hilb_one.mpr ⟨1, 1, 2, by simp, by norm_num⟩
  have e : hilb (2 : ℚ_[2]) 2 = 1 := hilb_one.mpr ⟨1, 1, 2, by simp, by norm_num⟩
  have f : hilb (5 : ℚ_[2]) 5 = 1 := by exact_mod_cast five r5 u5
  have n1 : (-1 : ℚ_[2]) ≠ 0 := by norm_num
  have n2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have n3 : (3 : ℚ_[2]) ≠ 0 := by norm_num
  have n5 : (5 : ℚ_[2]) ≠ 0 := by norm_num
  have n7 : (7 : ℚ_[2]) ≠ 0 := by norm_num
  have s3 : Sim (3 : ℚ_[2]) (-1 * 5) := (sim_iff_mul (mul_ne_zero n1 n5)).mpr (by
    have h := square_at_two (-15) (by decide)
    push_cast at h
    convert h using 1; norm_num)
  have s7 : Sim (7 : ℚ_[2]) (-1) := (sim_iff_mul n1).mpr (by
    have h := square_at_two (-7) (by decide)
    push_cast at h
    convert h using 1; norm_num)
  have right (x : ℚ_[2]) (hx : x ≠ 0) : hilb x 3 = hilb x (-1) * hilb x 5 := by
    rw [simRight s3 n3 (mul_ne_zero n1 n5), mul_right hx n1 n5]
  have g : hilb (3 : ℚ_[2]) 5 = hilb (-1 : ℚ_[2]) 5 * hilb (5 : ℚ_[2]) 5 := by
    rw [swap, right 5 n5, swap]
  have h : hilb (3 : ℚ_[2]) 3 =
      hilb (-1 : ℚ_[2]) (-1) * hilb (-1 : ℚ_[2]) 5 ^ 2 * hilb (5 : ℚ_[2]) 5 := by
    rw [right 3 n3, g, swap, right (-1) n1, sq]; simp only [mul_assoc]
  have i := right 2 n2
  have j := right (-1) n1
  have k : hilb (5 : ℚ_[2]) 7 = hilb (5 : ℚ_[2]) (-1) := simRight s7 n7 n1 5
  refine ⟨⟨by rw [h, a, d, f]; rfl, by rw [g, d, f]; rfl, by rw [i, swap, c, b]; rfl,
    by rw [j, a, d]; rfl, by rw [k, swap, d]⟩, ⟨a, b, c, d, e, f⟩, square_at_two, ⟨?_, s7⟩,
    h, g, i, j, k⟩
  have t : IsSquare ((3 : ℚ_[2]) / (-1 * 5)) := s3
  rwa [neg_one_mul] at t

end Arche.Drills.Items.EverySecondNumber
