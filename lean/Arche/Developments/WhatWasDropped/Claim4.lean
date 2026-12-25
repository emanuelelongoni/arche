import Arche.Developments.WhatWasDropped.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Identities

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.deriv.newton.what-was-dropped`, stated in the section
"Follow the tangent". The polynomial `r` has the two variables `X 0`, for `x`, and `X 1`, for `h`.
-/

open Polynomial

/-- `r` is what multiplies `h²` in the expansion of `f (x + h)`. -/
def Rest {R : Type*} [CommRing R] (f : R[X]) (r : MvPolynomial (Fin 2) R) : Prop :=
  ∀ x h : R, f.eval (x + h) =
    f.eval x + f.derivative.eval x * h + MvPolynomial.eval ![x, h] r * h ^ 2

/-- There is such a polynomial, with coefficients in the same ring. -/
theorem exists_rest {R : Type*} [CommRing R] (f : R[X]) : ∃ r, Rest f r := by
  obtain ⟨r, hr⟩ := (f.map (MvPolynomial.C (σ := Fin 2))).binom_expansion
    (MvPolynomial.X 0) (MvPolynomial.X 1)
  refine ⟨r, fun x h => ?_⟩
  have e := congrArg (MvPolynomial.eval ![x, h]) hr
  have c (g : R[X]) (y : MvPolynomial (Fin 2) R) : MvPolynomial.eval ![x, h]
      ((g.map (MvPolynomial.C (σ := Fin 2))).eval y) = g.eval (MvPolynomial.eval ![x, h] y) := by
    rw [eval_map, hom_eval₂]
    have : (MvPolynomial.eval ![x, h]).comp (MvPolynomial.C (σ := Fin 2)) = RingHom.id R := by
      ext; simp
    rw [this, eval₂_id]
  simpa [derivative_map, c] using e

/-- The distance from a zero after a step. -/
theorem distance {K : Type*} [Field K] {f : K[X]} {r : MvPolynomial (Fin 2) K} (hr : Rest f r)
    {x z : K} (hz : f.eval z = 0) (hx : f.derivative.eval x ≠ 0) :
    newton f x - z =
      MvPolynomial.eval ![x, z - x] r / f.derivative.eval x * (x - z) ^ 2 := by
  have e := hr x (z - x)
  rw [add_sub_cancel, hz] at e
  unfold newton
  field_simp
  linear_combination e

/-- The claim `m4`. -/
theorem certificate :
    (∀ {R : Type*} [CommRing R] (f : R[X]), ∃ r : MvPolynomial (Fin 2) R,
      -- the line with `r`
      (∀ x h : R, f.eval (x + h) =
        f.eval x + f.derivative.eval x * h + MvPolynomial.eval ![x, h] r * h ^ 2) ∧
      -- if `h` is chosen so that the first two terms cancel, the last one remains
      ∀ x u h : R, u * f.derivative.eval x = 1 → h = -(u * f.eval x) →
        f.eval (x + h) = MvPolynomial.eval ![x, h] r * h ^ 2) ∧
    -- the example `x³`
    (∀ {R : Type*} [CommRing R] (x h : R), (X ^ 3 : R[X]).eval (x + h) =
      (X ^ 3 : R[X]).eval x + (X ^ 3 : R[X]).derivative.eval x * h +
        MvPolynomial.eval ![x, h] (3 * MvPolynomial.X 0 + MvPolynomial.X 1) * h ^ 2) ∧
    -- in a field: the value after a step, and the distance from a zero after a step
    ∀ {K : Type*} [Field K] (f : K[X]) (r : MvPolynomial (Fin 2) K),
      (∀ x h : K, f.eval (x + h) =
        f.eval x + f.derivative.eval x * h + MvPolynomial.eval ![x, h] r * h ^ 2) →
      ∀ x : K, f.derivative.eval x ≠ 0 →
        (∀ h : K, h = -f.eval x / f.derivative.eval x →
          x + h = x - f.eval x / f.derivative.eval x ∧
          f.eval (x + h) = MvPolynomial.eval ![x, h] r * h ^ 2) ∧
        ∀ z : K, f.eval z = 0 → x - f.eval x / f.derivative.eval x - z =
          MvPolynomial.eval ![x, z - x] r / f.derivative.eval x * (x - z) ^ 2 := by
  refine ⟨fun f => ?_, fun x h => ?_, fun f r hr x hx => ⟨?_, fun z hz => distance hr hz hx⟩⟩
  · obtain ⟨r, hr⟩ := exists_rest f
    refine ⟨r, hr, fun x u h hu hh => ?_⟩
    rw [hr x h, add_eq_right, hh]
    linear_combination (-f.eval x) * hu
  · simp only [eval_pow, eval_X, derivative_X_pow, eval_mul, map_add, map_mul,
      map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat,
      eval_ofNat, Nat.add_one_sub_one]
    ring
  · rintro h rfl
    refine ⟨by ring, ?_⟩
    rw [hr x, add_eq_right]
    field_simp
    ring

end Arche.Developments.WhatWasDropped.Claim4
