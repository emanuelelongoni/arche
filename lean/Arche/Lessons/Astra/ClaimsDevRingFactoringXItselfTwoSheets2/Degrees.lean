import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets2.Degrees

open Polynomial

theorem product :
    degree ((2 * X + 1) * (3 * X + 1) : ℤ[X]) = 2 ∧
    degree ((2 * X + 1) * (3 * X + 1) : (ZMod 6)[X]) = 1 ∧
    degree ((2 * X + 1) * (2 * X + 1) : (ZMod 4)[X]) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (2 * X + 1) * (3 * X + 1) = (6 * X ^ 2 + 5 * X + 1 : ℤ[X]) by ring]
    compute_degree!
  · have h6 : (6 : (ZMod 6)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 6)[X] 6
    rw [show (2 * X + 1) * (3 * X + 1) = (5 * X + 1 : (ZMod 6)[X]) by
          linear_combination X ^ 2 * h6]
    simpa only [C_ofNat, C_1] using degree_linear (b := (1 : ZMod 6)) (show (5 : ZMod 6) ≠ 0 by decide)
  · let : Fact (1 < 4) := ⟨by decide⟩
    have h4 : (4 : (ZMod 4)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 4)[X] 4
    rw [show (2 * X + 1) * (2 * X + 1) = (1 : (ZMod 4)[X]) by
          linear_combination (X ^ 2 + X) * h4, degree_one]

def degreesAdd (R : Type*) [CommRing R] : Prop :=
  ∀ f g : R[X], f ≠ 0 → g ≠ 0 → (f * g).degree = f.degree + g.degree

private theorem domain (R : Type*) [CommRing R] [IsDomain R] : degreesAdd R :=
  fun _ _ _ _ => degree_mul

private theorem failure {R : Type*} [CommRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a * b = 0) : ¬ degreesAdd R := by
  intro h
  have e := h (C a) (C b) (C_ne_zero.mpr ha) (C_ne_zero.mpr hb)
  rw [← C_mul, hab, C_0, degree_zero, degree_C ha, degree_C hb, zero_add] at e
  exact WithBot.bot_ne_coe e

theorem whereAdd :
    degreesAdd ℤ ∧ ¬ degreesAdd (ZMod 9) ∧ degreesAdd (ZMod 7) ∧
    ¬ degreesAdd (ZMod 15) ∧ degreesAdd ℤ[X] := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨domain _, failure (a := 3) (b := 3) (by decide) (by decide) (by decide),
    domain _, failure (a := 3) (b := 5) (by decide) (by decide) (by decide), domain _⟩

end Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets2.Degrees
