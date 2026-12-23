import Mathlib.NumberTheory.Padics.Hensel
import Arche.Lessons.Diophantine.Three

namespace Arche.Lessons.Diophantine.FalseCongruence
open Polynomial

/-- The polynomial `t³ - 1 - p⁶`. -/
noncomputable def f (p : ℕ) [Fact p.Prime] : ℤ_[p][X] := X ^ 3 - C (1 + (p : ℤ_[p]) ^ 6)

variable (p : ℕ) [hp : Fact p.Prime]

lemma value : (f p).aeval (1 : ℤ_[p]) = -(p : ℤ_[p]) ^ 6 := by
  simp [f, aeval_def]

lemma slope : (f p).derivative.aeval (1 : ℤ_[p]) = 3 := by
  rw [f, derivative_sub, derivative_C, derivative_X_pow]; simp [aeval_def]

/-- The condition of Hensel's lemma at `1`, for `p ≠ 3` and for `p = 3`. -/
lemma close : ‖(f p).aeval (1 : ℤ_[p])‖ < ‖(f p).derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
  rw [value, slope, norm_neg, norm_pow, PadicInt.norm_p]
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_cases h : p = 3
  · subst h
    have : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by exact_mod_cast PadicInt.norm_p (p := 3)
    rw [this]; norm_num
  · have u : ‖(3 : ℤ_[p])‖ = 1 := by
      have : ‖((3 : ℤ) : ℤ_[p])‖ = 1 := by
        apply le_antisymm (PadicInt.norm_le_one _)
        by_contra k
        have := (PadicInt.norm_int_lt_one_iff_dvd 3).mp (not_le.mp k)
        have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (by exact_mod_cast this)
        exact h this
      exact_mod_cast this
    rw [u, one_pow]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ p1) (by norm_num)

/-- `1 + p⁶` is a cube in the `p`-adic integers. -/
lemma cubeRoot : ∃ z : ℤ_[p], z ^ 3 = 1 + (p : ℤ_[p]) ^ 6 ∧ z ≠ 0 := by
  obtain ⟨z, hz, -⟩ := hensels_lemma (close p)
  have e : z ^ 3 = 1 + (p : ℤ_[p]) ^ 6 := by
    simpa [f, aeval_def, sub_eq_zero] using hz
  refine ⟨z, e, ?_⟩
  rintro rfl
  have : ((1 + p ^ 6 : ℕ) : ℤ_[p]) = 0 := by push_cast; rw [← e]; norm_num
  have := Nat.cast_eq_zero.mp this
  omega

/-- Modulo `7` the cubes are `0, 1, -1`, so one of the numbers of a solution is divisible by `7`. -/
theorem seven (x y z : ℤ) (h : x ^ 3 + y ^ 3 = z ^ 3) : 7 ∣ x ∨ 7 ∣ y ∨ 7 ∣ z := by
  have k : ∀ a b c : ZMod 7, a ^ 3 + b ^ 3 = c ^ 3 → a = 0 ∨ b = 0 ∨ c = 0 := by decide
  have := k x y z (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 7) h)
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] using this

/-- nt.diophantine.false-congruence.witness -/
theorem falseCongruence :
    (¬ ∃ (p : ℕ) (_ : Fact p.Prime), ¬ ∃ x y z : ℤ_[p],
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 3 + y ^ 3 = z ^ 3) ∧
    (∀ (p : ℕ) (_ : Fact p.Prime), ∃ z : ℤ_[p], z ≠ 0 ∧ 1 ^ 3 + ((p : ℤ_[p]) ^ 2) ^ 3 = z ^ 3) ∧
    (¬ ∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 3 + y ^ 3 = z ^ 3) ∧
    ∀ x y z : ℤ, x ^ 3 + y ^ 3 = z ^ 3 → 7 ∣ x ∨ 7 ∣ y ∨ 7 ∣ z := by
  have main (p : ℕ) (_ : Fact p.Prime) :
      ∃ z : ℤ_[p], z ≠ 0 ∧ 1 ^ 3 + ((p : ℤ_[p]) ^ 2) ^ 3 = z ^ 3 := by
    obtain ⟨z, e, z0⟩ := cubeRoot p
    exact ⟨z, z0, by rw [e]; ring⟩
  refine ⟨?_, main, Three.three, seven⟩
  rintro ⟨p, hp, h⟩
  obtain ⟨z, z0, e⟩ := main p hp
  exact h ⟨1, (p : ℤ_[p]) ^ 2, z, one_ne_zero,
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero), z0, e⟩

end Arche.Lessons.Diophantine.FalseCongruence
