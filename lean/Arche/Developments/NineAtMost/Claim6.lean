import Arche.Lessons.Next.N1Cancel.FiniteRings
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

set_option autoImplicit false

namespace Arche.Developments.NineAtMost.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.cancel.few-divisors.nine-at-most`, stated in the section
"What did finiteness do?".

`Algebra K A` says that the ring `A` is a vector space over the field `K` in such a way that all maps
`x ↦ a x` and `x ↦ x a` are linear.
-/

open Arche.Lessons.Next.N1Cancel.FiniteRings

section

variable (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

include K

/-- If `a` kills only `0` from the left, then `a b = 1` for some `b`: the linear map `x ↦ a x` is
one-to-one, hence onto. -/
theorem reach_one_left {a : A} (h : ∀ x, a * x = 0 → x = 0) : ∃ b, a * b = 1 :=
  LinearMap.surjective_of_injective (f := LinearMap.mulLeft K a)
    ((injective_iff_map_eq_zero _).mpr h) 1

/-- If `a` kills only `0` from the right, then `b a = 1` for some `b`. -/
theorem reach_one_right {a : A} (h : ∀ x, x * a = 0 → x = 0) : ∃ b, b * a = 1 :=
  LinearMap.surjective_of_injective (f := LinearMap.mulRight K a)
    ((injective_iff_map_eq_zero _).mpr h) 1

/-- In a finite-dimensional algebra `a b = 1` implies `b a = 1`. -/
theorem other_side {a b : A} (hab : a * b = 1) : b * a = 1 := by
  obtain ⟨c, hbc⟩ := reach_one_left K (a := b) fun x hx => by
    calc x = a * b * x := by rw [hab, one_mul]
      _ = 0 := by rw [mul_assoc, hx, mul_zero]
  have hca : c = a := by
    calc c = a * b * c := by rw [hab, one_mul]
      _ = a := by rw [mul_assoc, hbc, mul_one]
  rwa [hca] at hbc

/-- In a finite-dimensional algebra over a field each `a ≠ 0` is a unit or a zero divisor on both
sides, and not both. -/
theorem no_third_kind {a : A} (ha : a ≠ 0) :
    (IsUnit a ∨ (IsLeftZeroDivisor a ∧ IsRightZeroDivisor a)) ∧
      ¬ (IsUnit a ∧ (IsLeftZeroDivisor a ∨ IsRightZeroDivisor a)) := by
  refine ⟨?_, fun ⟨hu, h⟩ => h.elim (unit_not_left hu) (unit_not_right hu)⟩
  by_cases hu : IsUnit a
  · exact Or.inl hu
  refine Or.inr ⟨?_, ?_⟩
  · by_contra h
    obtain ⟨b, hb⟩ := reach_one_left K (a := a) fun x hx => by
      by_contra hx0
      exact h ⟨ha, x, hx0, hx⟩
    exact hu (isUnit_iff_exists.mpr ⟨b, hb, other_side K hb⟩)
  · by_contra h
    obtain ⟨b, hb⟩ := reach_one_right K (a := a) fun x hx => by
      by_contra hx0
      exact h ⟨ha, x, hx0, hx⟩
    exact hu (isUnit_iff_exists.mpr ⟨b, other_side K hb, hb⟩)

end

/-- The claim `m6`. -/
theorem certificate :
    -- every real `n` by `n` matrix is `0`, or a unit, or a zero divisor on both sides
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      M = 0 ∨ IsUnit M ∨ (IsLeftZeroDivisor M ∧ IsRightZeroDivisor M)) ∧
    -- the same for every ring that is a finite-dimensional algebra over a field
    (∀ (K A : Type*) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (a : A),
      a = 0 ∨ IsUnit a ∨ (IsLeftZeroDivisor a ∧ IsRightZeroDivisor a)) ∧
    -- there a unit is not a zero divisor on any side, and `a b = 1` implies `b a = 1`
    (∀ (K A : Type*) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
      (∀ a : A, IsUnit a → ¬ IsLeftZeroDivisor a ∧ ¬ IsRightZeroDivisor a) ∧
      ∀ a b : A, a * b = 1 → b * a = 1) := by
  refine ⟨fun n M => ?_, fun K A _ _ _ _ a => ?_, fun K A _ _ _ _ =>
    ⟨fun a hu => ⟨unit_not_left hu, unit_not_right hu⟩, fun a b => other_side K⟩⟩
  · by_cases h : M = 0
    · exact Or.inl h
    · exact Or.inr (no_third_kind ℝ h).1
  · by_cases h : a = 0
    · exact Or.inl h
    · exact Or.inr (no_third_kind K h).1

end Arche.Developments.NineAtMost.Claim6
