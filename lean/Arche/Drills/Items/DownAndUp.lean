import Arche.Drills.Items.NeverAlone
import Arche.Lessons.QuadraticForms.Ternary
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.DownAndUp

/-!
Certificates for the drills of
`library/drills/dev.nt.quadratic.ternary.down-and-up.yaml`.

`FailsAt v a b` is taken from the certificates of `never-alone`: the equation `z² = ax² + by²` has
only the solution zero in `ℚ_p`, for `v` a prime `p`, or in the real numbers, for `v = ∞`.
-/

open Arche.Lessons.QuadraticForms Shared NeverAlone

/-- The equation `z² = ax² + by²` has a solution in integers that are not all `0`. -/
def HasSolution (a b : ℤ) : Prop :=
  ∃ x y z : ℤ, (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2

/-- A solution other than zero in fractions gives one in integers, and conversely. -/
theorem integers_iff (a b : ℤ) : HasSolution a b ↔ Solvable (a : ℚ) b := by
  constructor
  · rintro ⟨x, y, z, ne, e⟩
    exact ⟨x, y, z, by simpa using ne, by exact_mod_cast e⟩
  · rintro ⟨x, y, z, ne, e⟩
    have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    have hz : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    have ex := Rat.mul_den_eq_num x
    have ey := Rat.mul_den_eq_num y
    have ez := Rat.mul_den_eq_num z
    refine ⟨x.num * y.den * z.den, y.num * x.den * z.den, z.num * x.den * y.den, ?_, ?_⟩
    · simpa [Rat.den_ne_zero] using ne
    · have h : ((z.num * x.den * y.den : ℤ) : ℚ) ^ 2 =
          a * ((x.num * y.den * z.den : ℤ) : ℚ) ^ 2 + b * ((y.num * x.den * z.den : ℤ) : ℚ) ^ 2 := by
        push_cast
        rw [← ex, ← ey, ← ez]
        linear_combination ((x.den : ℚ) * y.den * z.den) ^ 2 * e
      exact_mod_cast h

/-- A solution in integers that are not all `0` excludes that the equation fails at a place. -/
theorem no_failure {a b : ℤ} (h : HasSolution a b) (v : Place) : ¬ FailsAt v a b :=
  (not_fails_iff v a b).mpr (Ternary.everywhere ((integers_iff a b).mp h) v)

/-- If `t² - a = bb'` with `b, b' ≠ 0`, then `b` may be replaced by `b'`: one of the two equations has
a solution other than zero exactly if the other one has. -/
theorem replace {a b b' t : ℤ} (hb : b ≠ 0) (hb' : b' ≠ 0) (e : t ^ 2 - a = b * b') :
    HasSolution a b ↔ HasSolution a b' := by
  rw [integers_iff, integers_iff, ← hilb_one, ← hilb_one,
    Ternary.replace (K := ℚ) (t := t) (Int.cast_ne_zero.mpr hb) (Int.cast_ne_zero.mpr hb')
      (by exact_mod_cast (by linear_combination e : t ^ 2 = a + b * b'))]

/-- `.../five-and-forty-one`: the only integers `t` and `b'` with `0 < t ≤ 20` and `t² - 5 = 41b'` are
`13` and `4`, and `13` is the only such `t` for which `41` divides `t² - 5`. The square roots of `5`
modulo `41` are `13` and `28 = 41 - 13`, and `28` is larger than `20`. The number `41` may be replaced
by `4`: `z² = 5x² + 41y²` has a solution in integers that are not all `0` exactly if `z² = 5x² + 4y²`
has one, and `x = 0`, `y = 1`, `z = 2` is one. -/
theorem five_and_forty_one :
    (∀ t b' : ℤ, 0 < t ∧ t ≤ 20 ∧ t ^ 2 - 5 = 41 * b' ↔ t = 13 ∧ b' = 4) ∧
    (∀ t : ℤ, 0 < t → t ≤ 20 → (41 ∣ t ^ 2 - 5 ↔ t = 13)) ∧
    (13 : ℤ) ^ 2 = 169 ∧ (169 : ℤ) = 5 + 4 * 41 ∧
    (∀ t : ZMod 41, t ^ 2 = 5 ↔ t = 13 ∨ t = 28) ∧ (41 - 13 : ℤ) = 28 ∧ (20 : ℤ) < 28 ∧
    (HasSolution 5 41 ↔ HasSolution 5 4) ∧ IsSquare (4 : ℤ) ∧
    (2 : ℤ) ^ 2 = 5 * 0 ^ 2 + 4 * 1 ^ 2 ∧ HasSolution 5 41 := by
  have only (t : ℤ) (h0 : 0 < t) (h1 : t ≤ 20) : 41 ∣ t ^ 2 - 5 ↔ t = 13 := by
    interval_cases t <;> decide
  have r : HasSolution 5 41 ↔ HasSolution 5 4 :=
    replace (t := 13) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun t b' => ⟨?_, ?_⟩, only, by norm_num, by norm_num, by decide, by norm_num, by norm_num,
    r, ⟨2, by norm_num⟩, by norm_num, r.mpr ⟨0, 1, 2, by simp, by norm_num⟩⟩
  · rintro ⟨h0, h1, e⟩
    obtain rfl := (only t h0 h1).mp ⟨b', e⟩
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The way of the note, for all integers `a, b ≠ 0`: the equation `z² = ax² + by²` has a solution in
integers that are not all `0` exactly if it fails neither in the real numbers nor at an odd prime that
divides `a` or `b`. -/
theorem decide_it (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    HasSolution a b ↔ ¬ FailsAt .infinite a b ∧
      ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ((p : ℕ) : ℤ) ∣ a ∨ ((p : ℕ) : ℤ) ∣ b →
        ¬ FailsAt (.prime p) a b := by
  constructor
  · exact fun h => ⟨no_failure h _, fun p _ _ => no_failure h _⟩
  · rintro ⟨i, h⟩
    rw [integers_iff]
    refine ((Ternary.ternary a b (by exact_mod_cast ha) (by exact_mod_cast hb)).2 (at' 2)) ?_
    intro v hv
    rw [← not_fails_iff]
    cases v with
    | infinite => exact i
    | prime p =>
      have p2 : (p : ℕ) ≠ 2 := fun e => hv (congrArg Place.prime (Subtype.ext e))
      by_cases d : ((p : ℕ) : ℤ) ∣ a ∨ ((p : ℕ) : ℤ) ∣ b
      · exact h p p2 d
      · rw [not_or] at d
        exact at_units p p2 d.1 d.2

/-- `.../which-have-solutions`: the equations with `(a, b) = (2, 7)`, `(-1, 13)`, `(5, 11)` have a
solution in integers that are not all `0`, and those with `(3, 5)`, `(-2, -3)`, `(3, 7)` have none.
With the reasons of the explanation: the three solutions, and that the other three equations have only
the solution zero in `ℚ_3`, in the real numbers and in `ℚ_7`. And with the way of the note, for all
integers `a, b ≠ 0`: it is enough to look at the real numbers and at the odd primes that divide a
coefficient. -/
theorem which_have_solutions :
    (HasSolution 2 7 ∧ ¬ HasSolution 3 5 ∧ HasSolution (-1) 13 ∧ ¬ HasSolution (-2) (-3) ∧
      HasSolution 5 11 ∧ ¬ HasSolution 3 7) ∧
    ((3 : ℤ) ^ 2 = 2 + 7 ∧ (3 : ℤ) ^ 2 = -2 ^ 2 + 13 ∧ (4 : ℤ) ^ 2 = 5 + 11) ∧
    (FailsAt (at' 3) 3 5 ∧ ¬ IsSquare (5 : ZMod 3)) ∧
    FailsAt .infinite (-2) (-3) ∧
    (FailsAt (at' 7) 3 7 ∧ ¬ IsSquare (3 : ZMod 7)) ∧
    (∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (HasSolution a b ↔ ¬ FailsAt .infinite a b ∧
      ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ((p : ℕ) : ℤ) ∣ a ∨ ((p : ℕ) : ℤ) ∣ b →
        ¬ FailsAt (.prime p) a b)) := by
  have three : FailsAt (at' 3) 3 5 := by
    have h := (at_divisor ⟨3, by norm_num⟩ (by decide) (a := 5) (m := 1) (by decide)
      (by decide)).mpr (by decide)
    rw [fails_swap] at h
    norm_num at h; exact h
  have seven : FailsAt (at' 7) 3 7 := by
    have h := (at_divisor ⟨7, by norm_num⟩ (by decide) (a := 3) (m := 1) (by decide)
      (by decide)).mpr (by decide)
    norm_num at h; exact h
  have real : FailsAt .infinite (-2) (-3) := by rw [at_infinity]; norm_num
  exact ⟨⟨⟨1, 1, 3, by simp, by norm_num⟩, fun h => no_failure h (at' 3) (by exact_mod_cast three),
      ⟨2, 1, 3, by simp, by norm_num⟩, fun h => no_failure h .infinite (by exact_mod_cast real),
      ⟨1, 1, 4, by simp, by norm_num⟩, fun h => no_failure h (at' 7) (by exact_mod_cast seven)⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, ⟨three, by decide⟩, real, ⟨seven, by decide⟩, decide_it⟩

/-- `.../climb-one-step`: the formulas of the question give a solution of `z² = ax² + by²` over every
commutative ring. With `a = 3`, `b = -11`, `b' = -2`, `t = 5` and `X = Y = Z = 1` the two conditions
hold, and the formulas give exactly `x = 6`, `y = -2`, `z = 8`, where `64 = 3 · 36 - 11 · 4`. The signs
of `x`, `y` and `z` do not matter for the equation. -/
theorem climb_one_step :
    (∀ (R : Type*) [CommRing R] (a b b' t X Y Z : R), t ^ 2 - a = b * b' →
      Z ^ 2 = a * X ^ 2 + b' * Y ^ 2 →
      (t * Z + a * X) ^ 2 = a * (Z + t * X) ^ 2 + b * (b' * Y) ^ 2) ∧
    ((5 : ℤ) ^ 2 - 3 = -11 * -2 ∧ (1 : ℤ) ^ 2 = 3 * 1 ^ 2 - 2 * 1 ^ 2) ∧
    (∀ a b b' t X Y Z x y z : ℤ, a = 3 → b = -11 → b' = -2 → t = 5 → X = 1 → Y = 1 → Z = 1 →
      (z = t * Z + a * X ∧ x = Z + t * X ∧ y = b' * Y ↔ x = 6 ∧ y = -2 ∧ z = 8)) ∧
    ((8 : ℤ) ^ 2 = 3 * 6 ^ 2 - 11 * (-2) ^ 2 ∧ (64 : ℤ) = 3 * 36 - 11 * 4) ∧
    (∀ (R : Type*) [CommRing R] (a b x y z x' y' z' : R), x' = x ∨ x' = -x → y' = y ∨ y' = -y →
      z' = z ∨ z' = -z →
      (z' ^ 2 = a * x' ^ 2 + b * y' ^ 2 ↔ z ^ 2 = a * x ^ 2 + b * y ^ 2)) := by
  refine ⟨fun R _ a b b' t X Y Z h e => ?_, by norm_num, ?_, by norm_num, ?_⟩
  · linear_combination (Z ^ 2 - a * X ^ 2) * h + b * b' * e
  · rintro a b b' t X Y Z x y z rfl rfl rfl rfl rfl rfl rfl
    norm_num
    tauto
  · rintro R _ a b x y z x' y' z' (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> simp only [neg_sq]

end Arche.Drills.Items.DownAndUp
