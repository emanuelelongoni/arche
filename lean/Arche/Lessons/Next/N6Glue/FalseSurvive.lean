import Arche.Lessons.Category.Universal
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
Commutative rings that are glued along the integers. `Pushout f g i j` is the universal property of
`Universal`. That pushouts of commutative rings exist is taken from Mathlib.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.FalseSurvive

open CategoryTheory Polynomial Arche.Lessons.Category.Universal

/-- The multiples of `2y` in `ℤ[y]`. -/
noncomputable def multiples : Ideal ℤ[X] := Ideal.span {2 * X}

/-- The ring `B = ℤ[y]/(2y)`. -/
abbrev B : Type := ℤ[X] ⧸ multiples

/-- The class of `y` in `B`. -/
noncomputable def y : B := Ideal.Quotient.mk multiples X

theorem two_y : (2 : B) * y = 0 := by
  have : Ideal.Quotient.mk multiples (2 * X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rwa [map_mul, map_ofNat] at this

/-- Step 1. The homomorphism `B → ℤ` with `y ↦ 0`. -/
noncomputable def toInt : B →+* ℤ :=
  Ideal.Quotient.lift multiples (evalRingHom 0) fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp

/-- Step 1. The integers lie in `B`, since `B → ℤ` is the identity on them. -/
theorem int_injective : Function.Injective (Int.castRingHom B) := by
  have back (n : ℤ) : toInt (Int.castRingHom B n) = n := by simp
  exact Function.LeftInverse.injective back

/-- Step 1. The multiples of `2y` have even coefficients, and `y` has not. -/
theorem y_ne_zero : y ≠ 0 := by
  intro h
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have even (n : ℕ) : (2 * X * q).coeff n = 2 * (X * q).coeff n := by
    rw [mul_assoc, ← C_ofNat, coeff_C_mul]
  have := congrArg (fun p : ℤ[X] => p.coeff 1) hq
  simp only [even, coeff_X_one] at this
  omega

/-- Step 2. In every commutative ring under `ℚ` and `B` the element `y` becomes `0`. -/
theorem y_dies {P : Type*} [CommRing P] (i : ℚ →+* P) (j : B →+* P) : j y = 0 := by
  have two : i 2 = j 2 := by rw [map_ofNat, map_ofNat]
  calc
    j y = i (1 / 2 * 2) * j y := by norm_num
    _ = i (1 / 2) * j 2 * j y := by rw [map_mul, two]
    _ = i (1 / 2) * j (2 * y) := by rw [map_mul j, mul_assoc]
    _ = 0 := by rw [two_y, map_zero, mul_zero]

/-- cat.glue.false-survive.witness. The two maps out of `ℤ` are injective, `y` is not `0` in `B`, and it
becomes `0` in every commutative ring that receives `ℚ` and `B`. There is a pushout, its leg from `B` is
not injective, and so the claim is false. -/
theorem falseSurvive :
    Function.Injective (Int.castRingHom ℚ) ∧ Function.Injective (Int.castRingHom B) ∧ y ≠ 0 ∧
    (∀ {P : Type} [CommRing P] (_ : ℚ →+* P) (j : B →+* P), j y = 0 ∧ ¬ Function.Injective j) ∧
    (∃ (P : CommRingCat.{0}) (i : CommRingCat.of ℚ ⟶ P) (j : CommRingCat.of B ⟶ P),
      Pushout (CommRingCat.ofHom (Int.castRingHom ℚ)) (CommRingCat.ofHom (Int.castRingHom B)) i j ∧
        ¬ Function.Injective j.hom) ∧
    ¬ ∀ {C A B P : CommRingCat.{0}} (f : C ⟶ A) (g : C ⟶ B) (i : A ⟶ P) (j : B ⟶ P),
      Function.Injective f.hom → Function.Injective g.hom → Pushout f g i j →
        Function.Injective i.hom ∧ Function.Injective j.hom := by
  have dies {P : Type} [CommRing P] (i : ℚ →+* P) (j : B →+* P) :
      j y = 0 ∧ ¬ Function.Injective j :=
    ⟨y_dies i j, fun h => y_ne_zero (h ((y_dies i j).trans (map_zero j).symm))⟩
  have rat : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have pushout : ∃ (P : CommRingCat.{0}) (i : CommRingCat.of ℚ ⟶ P) (j : CommRingCat.of B ⟶ P),
      Pushout (CommRingCat.ofHom (Int.castRingHom ℚ)) (CommRingCat.ofHom (Int.castRingHom B)) i j := by
    refine ⟨_, Limits.pushout.inl _ _, Limits.pushout.inr _ _, Limits.pushout.condition,
      fun T a b h => ⟨Limits.pushout.desc a b h, ⟨by simp, by simp⟩, ?_⟩⟩
    rintro u ⟨ha, hb⟩
    exact Limits.pushout.hom_ext (by simpa using ha) (by simpa using hb)
  obtain ⟨P, i, j, h⟩ := pushout
  refine ⟨rat, int_injective, y_ne_zero, dies, ⟨P, i, j, h, (dies i.hom j.hom).2⟩, fun claim => ?_⟩
  exact (dies i.hom j.hom).2 (claim _ _ i j rat int_injective h).2

end Arche.Lessons.Next.N6Glue.FalseSurvive
