import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Coset.Defs

set_option autoImplicit false

namespace Arche.Developments.OrbitMapFibres.Claim1

/-!
Certificate for the claim `m1` of the reading `dev.grp.actions.orbit-map.fibres-are-cosets`
(the passage "Let the real numbers turn a circle").

The circle is `Circle`, the complex numbers of modulus one. The number `t` turns it by `t` full
turns: `turn t x = exp (2πit) · x`. The group is `ℝ` under addition, and `wholeNumbers` is its
subgroup `ℤ`.

The route is that of the reading. The turns form an action; every point can be carried to every
other; a turn by `t` leaves a point where it is exactly when `t` is a whole number. Then the
argument for cosets: `s` and `t` carry `x` to the same point iff `-s + t` leaves `x` alone, iff
`s` and `t` lie in one coset of `ℤ`. Read from right to left this makes the map on cosets well
defined, and from left to right it makes it injective. Mathlib's own bijection between `ℝ ⧸ ℤ` and
the circle is not used.
-/

/-- The turn of the circle by `t` full turns: multiplication by `exp (2πit)`. -/
noncomputable def turn (t : ℝ) (x : Circle) : Circle := Circle.exp (2 * Real.pi * t) * x

/-- The whole numbers, as a subgroup of the additive group of real numbers. -/
def wholeNumbers : AddSubgroup ℝ := (Int.castAddHom ℝ).range

theorem mem_wholeNumbers (t : ℝ) : t ∈ wholeNumbers ↔ ∃ n : ℤ, t = n := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩

/-- The turn, written out in the complex numbers. -/
theorem coe_turn (t : ℝ) (x : Circle) :
    (turn t x : ℂ) = Complex.exp (2 * Real.pi * t * Complex.I) * x := by
  simp [turn, Circle.coe_exp]

/-- First law of an action. -/
theorem turn_zero (x : Circle) : turn 0 x = x := by
  simp [turn]

/-- Second law of an action. -/
theorem turn_add (s t : ℝ) (x : Circle) : turn (s + t) x = turn s (turn t x) := by
  simp only [turn, mul_add, Circle.exp_add, mul_assoc]

/-- Every point can be carried to every other. -/
theorem turn_transitive (x y : Circle) : ∃ t : ℝ, turn t x = y := by
  refine ⟨Complex.arg (y * x⁻¹ : Circle) / (2 * Real.pi), ?_⟩
  have h : 2 * Real.pi * (Complex.arg (y * x⁻¹ : Circle) / (2 * Real.pi))
      = Complex.arg (y * x⁻¹ : Circle) := by
    field_simp
  rw [turn, h, Circle.exp_arg, inv_mul_cancel_right]

/-- A turn by `t` leaves a point where it is exactly when `t` is a whole number. -/
theorem turn_eq_self (t : ℝ) (x : Circle) : turn t x = x ↔ ∃ n : ℤ, t = n := by
  rw [turn, mul_eq_right, Circle.exp_eq_one]
  refine exists_congr fun n => ?_
  rw [mul_comm (n : ℝ)]
  exact mul_right_inj' Real.two_pi_pos.ne'

/-- Two numbers carry `x` to the same point iff they lie in the same coset of `ℤ`. Go to that point
by `t` and come back by `-s`. -/
theorem turn_eq_turn_iff (x : Circle) (s t : ℝ) :
    turn s x = turn t x ↔ (s : ℝ ⧸ wholeNumbers) = (t : ℝ ⧸ wholeNumbers) := by
  rw [QuotientAddGroup.eq, mem_wholeNumbers, ← turn_eq_self (-s + t) x, turn_add]
  constructor
  · intro h
    rw [← h, ← turn_add, neg_add_cancel, turn_zero]
  · intro h
    calc turn s x = turn s (turn (-s) (turn t x)) := by rw [h]
      _ = turn t x := by rw [← turn_add, add_neg_cancel, turn_zero]

/-- The map on cosets, `t + ℤ ↦ t · x`. It is well defined by `turn_eq_turn_iff`. -/
noncomputable def cosetMap (x : Circle) : ℝ ⧸ wholeNumbers → Circle :=
  Quotient.lift (fun t : ℝ => turn t x) fun s t h =>
    (turn_eq_turn_iff x s t).2 (Quotient.sound h)

theorem cosetMap_coe (x : Circle) (t : ℝ) : cosetMap x (t : ℝ ⧸ wholeNumbers) = turn t x := rfl

theorem cosetMap_bijective (x : Circle) : Function.Bijective (cosetMap x) := by
  constructor
  · intro a b h
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact (turn_eq_turn_iff x s t).1 h
  · intro y
    obtain ⟨t, ht⟩ := turn_transitive x y
    exact ⟨(t : ℝ ⧸ wholeNumbers), ht⟩

/-- The claim `m1`: the turn by `t` is multiplication by `exp (2πit)`; the turns form an action of
the additive group `ℝ` on the circle; it is transitive; the turn by `t` fixes a point iff `t` is a
whole number; and for each point `x` the rule `t + ℤ ↦ t · x` is well defined (equal cosets give
equal points, and there is a map on the cosets with these values) and a bijection from the cosets
of `ℤ` to the circle. -/
theorem certificate :
    (∀ (t : ℝ) (x : Circle),
      (turn t x : ℂ) = Complex.exp (2 * Real.pi * t * Complex.I) * x) ∧
    ((∀ x : Circle, turn 0 x = x) ∧
      ∀ (s t : ℝ) (x : Circle), turn (s + t) x = turn s (turn t x)) ∧
    (∀ x y : Circle, ∃ t : ℝ, turn t x = y) ∧
    (∀ (t : ℝ) (x : Circle), turn t x = x ↔ ∃ n : ℤ, t = n) ∧
    (∀ t : ℝ, t ∈ wholeNumbers ↔ ∃ n : ℤ, t = n) ∧
    ∀ x : Circle,
      (∀ s t : ℝ, (s : ℝ ⧸ wholeNumbers) = (t : ℝ ⧸ wholeNumbers) → turn s x = turn t x) ∧
      ∃ φ : ℝ ⧸ wholeNumbers → Circle,
        (∀ t : ℝ, φ (t : ℝ ⧸ wholeNumbers) = turn t x) ∧ Function.Bijective φ :=
  ⟨coe_turn, ⟨turn_zero, turn_add⟩, turn_transitive, turn_eq_self, mem_wholeNumbers,
    fun x => ⟨fun s t => (turn_eq_turn_iff x s t).2,
      cosetMap x, cosetMap_coe x, cosetMap_bijective x⟩⟩

end Arche.Developments.OrbitMapFibres.Claim1
