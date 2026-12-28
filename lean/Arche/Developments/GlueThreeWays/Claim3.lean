import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.GlueThreeWays.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.spec.glue.three-ways`, in the section "When the pieces are
not known to be one thing". The ring of fractions with the powers of `f` as denominators is
`Localization.Away f`.
-/

/-- The fraction `a / f` in the ring of fractions with the powers of `f` as denominators. -/
noncomputable def frac {R : Type*} [CommRing R] (a f : R) : Localization.Away f :=
  IsLocalization.mk' _ a (⟨f, Submonoid.mem_powers f⟩ : Submonoid.powers f)

/-- When an element of the ring is equal to a fraction `a / f`. -/
theorem eq_frac {R : Type*} [CommRing R] {a f x : R} :
    algebraMap R (Localization.Away f) x = frac a f ↔ ∃ m : ℕ, f ^ m * (x * f - a) = 0 := by
  rw [frac, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul,
    IsLocalization.eq_iff_exists (Submonoid.powers f)]
  constructor
  · rintro ⟨⟨_, m, rfl⟩, h⟩
    exact ⟨m, by rw [mul_sub]; exact sub_eq_zero.2 h⟩
  · rintro ⟨m, h⟩
    exact ⟨⟨_, m, rfl⟩, by rw [mul_sub] at h; exact sub_eq_zero.1 h⟩

/-- The powers of `2` in `ℤ/6`. -/
theorem two_pow (m : ℕ) : (2 : ZMod 6) ^ m = 1 ∨ (2 : ZMod 6) ^ m = 2 ∨ (2 : ZMod 6) ^ m = 4 := by
  induction m with
  | zero => exact .inl (pow_zero _)
  | succ m ih => rw [pow_succ]; rcases ih with h | h | h <;> rw [h] <;> decide

/-- The powers of `3` in `ℤ/6`. -/
theorem three_pow (m : ℕ) : (3 : ZMod 6) ^ m = 1 ∨ (3 : ZMod 6) ^ m = 3 := by
  induction m with
  | zero => exact .inl (pow_zero _)
  | succ m ih => rw [pow_succ]; rcases ih with h | h <;> rw [h] <;> decide

/-- `x` is `1/2` in the first ring of fractions exactly if `x` is `2` modulo `3`. -/
theorem half_iff (x : ZMod 6) :
    algebraMap (ZMod 6) (Localization.Away (2 : ZMod 6)) x = frac 1 2 ↔ x = 2 ∨ x = 5 := by
  rw [eq_frac]
  constructor
  · rintro ⟨m, h⟩
    rcases two_pow m with e | e | e <;> rw [e] at h <;> revert x <;> decide
  · exact fun h => ⟨1, by rcases h with rfl | rfl <;> decide⟩

/-- `x` is `0/3` in the second ring of fractions exactly if `x` is even. -/
theorem zero_iff (x : ZMod 6) :
    algebraMap (ZMod 6) (Localization.Away (3 : ZMod 6)) x = frac 0 3 ↔ x = 0 ∨ x = 2 ∨ x = 4 := by
  rw [eq_frac]
  constructor
  · rintro ⟨m, h⟩
    rcases three_pow m with e | e <;> rw [e] at h <;> revert x <;> decide
  · exact fun h => ⟨0, by rcases h with rfl | rfl | rfl <;> decide⟩

/-- The claim `m3`. The two maps to the ring with the powers of `2 · 3` as denominators are the only
ring maps that respect the maps from `ℤ/6`. -/
theorem certificate :
    -- with the powers of `6 = 0` as denominators all elements are equal
    ((2 * 3 : ZMod 6) = 0 ∧ (∀ x y : Localization.Away (2 * 3 : ZMod 6), x = y) ∧
      IsLocalization.Away.awayToAwayRight (P := Localization.Away (2 * 3 : ZMod 6))
          (2 : ZMod 6) 3 (frac (1 : ZMod 6) 2) =
        IsLocalization.Away.awayToAwayLeft (P := Localization.Away (2 * 3 : ZMod 6))
          (3 : ZMod 6) 2 (frac (0 : ZMod 6) 3)) ∧
    -- `-1` is not `0/3`
    algebraMap (ZMod 6) (Localization.Away (3 : ZMod 6)) (-1) ≠ frac 0 3 ∧
    -- `2` is `1/2` and `0/3`, and it is the only such element
    (∀ x : ZMod 6, (algebraMap (ZMod 6) (Localization.Away (2 : ZMod 6)) x = frac 1 2 ∧
      algebraMap (ZMod 6) (Localization.Away (3 : ZMod 6)) x = frac 0 3) ↔ x = 2) := by
  have h0 : (2 * 3 : ZMod 6) = 0 := by decide
  have all : ∀ x y : Localization.Away (2 * 3 : ZMod 6), x = y := by
    have : Subsingleton (Localization.Away (2 * 3 : ZMod 6)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (2 * 3 : ZMod 6))
        ⟨1, (pow_one _).trans h0⟩
    exact fun x y => Subsingleton.elim x y
  refine ⟨⟨h0, all, all _ _⟩, ?_, fun x => ?_⟩
  · rw [Ne, zero_iff]
    decide
  · rw [half_iff, zero_iff]
    revert x
    decide

end Arche.Developments.GlueThreeWays.Claim3
