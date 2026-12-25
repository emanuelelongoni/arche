import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOrdinaryIntegersKnow.Claim7

/-!
Certificate for the claim `m7` of `dev.nt.whole.norm.what-ordinary-integers-know`, stated in the
problem "A prime as norm".

`Algebra.norm ℚ` is the determinant of the multiplication map. `GaussianInt` is the ring of all
`a + bi` with integers `a` and `b`, and `Zsqrtd.norm` is the norm `a² + b²` there.
-/

open NumberField

/-- A sum of two integer squares is not 3. -/
theorem not_three (a b : ℤ) : a ^ 2 + b ^ 2 ≠ 3 := by
  intro h
  have a1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have a2 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have b1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  have b2 : -1 ≤ b := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> omega

/-- The norm of `a + bi` is `a² + b²`. -/
theorem norm_eq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

/-- The claim `m7`. -/
theorem certificate :
    -- (a)
    (∀ {K : Type*} [Field K] [NumberField K] (α : 𝓞 K) (p : ℕ), p.Prime →
      Algebra.norm ℚ (α : K) = p ∨ Algebra.norm ℚ (α : K) = -p →
      ∀ β γ : 𝓞 K, α = β * γ → IsUnit β ∨ IsUnit γ) ∧
    -- (b) 3 cannot be split in the Gaussian integers
    (∀ β γ : GaussianInt, 3 = β * γ → IsUnit β ∨ IsUnit γ) ∧
    -- its norm is 9, among the Gaussian integers and in every number field of degree 2
    (∀ z : GaussianInt, z.norm = z.re ^ 2 + z.im ^ 2) ∧ (3 : GaussianInt).norm = 9 ∧
    (∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      Algebra.norm ℚ (3 : K) = 9) ∧
    ¬ Nat.Prime 9 ∧
    -- 3 is not a sum of two squares
    ¬ ∃ a b : ℤ, a ^ 2 + b ^ 2 = 3 := by
  refine ⟨?_, ?_, norm_eq, by decide, ?_, by norm_num, fun ⟨a, b, h⟩ => not_three a b h⟩
  · intro K _ _ α p hp hα β γ h
    have unit (x : 𝓞 K) (hx : (Algebra.norm ℤ x).natAbs = 1) : IsUnit x := by
      rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm, ← Algebra.coe_norm_int]
      have : |Algebra.norm ℤ x| = 1 := by rw [Int.abs_eq_natAbs, hx]; rfl
      exact_mod_cast this
    have size : (Algebra.norm ℤ α).natAbs = p := by
      rw [← Algebra.coe_norm_int] at hα
      rcases hα with e | e
      · have : Algebra.norm ℤ α = p := by exact_mod_cast e
        rw [this]; rfl
      · have : Algebra.norm ℤ α = -p := by exact_mod_cast e
        rw [this, Int.natAbs_neg]; rfl
    rw [h, map_mul, Int.natAbs_mul] at size
    rcases Nat.prime_mul_iff.mp (size ▸ hp) with ⟨-, e⟩ | ⟨-, e⟩
    · exact Or.inr (unit γ e)
    · exact Or.inl (unit β e)
  · intro β γ h
    have product : β.norm * γ.norm = 9 := by
      rw [← Zsqrtd.norm_mul, ← h]
      decide
    have hβ : 0 ≤ β.norm := by rw [norm_eq]; positivity
    have ne : β.norm ≠ 3 := by rw [norm_eq]; exact not_three _ _
    have dvd : β.norm ∣ 9 := ⟨_, product.symm⟩
    have le := Int.le_of_dvd (by norm_num) dvd
    have cases : β.norm = 1 ∨ γ.norm = 1 := by
      generalize β.norm = m at *
      generalize γ.norm = n at *
      interval_cases m <;> omega
    rcases cases with e | e
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp (by rw [e]; rfl))
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (by rw [e]; rfl))
  · intro K _ _ two
    have := Algebra.norm_algebraMap (S := K) (3 : ℚ)
    rw [two, map_ofNat] at this
    rw [this]
    norm_num

end Arche.Developments.WhatOrdinaryIntegersKnow.Claim7
