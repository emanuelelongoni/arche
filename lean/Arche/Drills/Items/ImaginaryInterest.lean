import Mathlib.Analysis.SpecialFunctions.Complex.Log

set_option autoImplicit false

namespace Arche.Drills.Items.ImaginaryInterest

/-!
Certificates for two drills of `library/drills/dev.ana.exp.euler.imaginary-interest.yaml`.

`exp` is the complex exponential function, and the length is the absolute value.
-/

open Complex

/-- `length-and-angle`: the numbers `z` for which `eᶻ` has the length `1` are exactly those on the
imaginary axis, `re z = 0`. They are not the `z` with `|z| = 1`, not `0` alone, and not the real
`z`. The explanation: `|e^(x + iy)| = eˣ`, and this is `1` exactly for `x = 0`. The notes: `|1| =
1`, and at `1` the length is `e ≠ 1`; `e⁰ = 1`, and `e^(iπ) = -1`, which has the length `1`; for
real `x` the value is the positive number `eˣ`, and this is its length. -/
theorem length_and_angle :
    {z : ℂ | ‖exp z‖ = 1} = {z | z.re = 0} ∧
    ({z : ℂ | ‖exp z‖ = 1} ≠ {z | ‖z‖ = 1} ∧ {z : ℂ | ‖exp z‖ = 1} ≠ {0} ∧
      {z : ℂ | ‖exp z‖ = 1} ≠ {z | z.im = 0}) ∧
    (∀ x y : ℝ, ‖exp (x + y * I)‖ = Real.exp x) ∧ (∀ x : ℝ, Real.exp x = 1 ↔ x = 0) ∧
    (‖(1 : ℂ)‖ = 1 ∧ ‖exp 1‖ = Real.exp 1 ∧ Real.exp 1 ≠ 1) ∧
    (exp 0 = 1 ∧ exp (I * Real.pi) = -1 ∧ ‖(-1 : ℂ)‖ = 1 ∧ I * Real.pi ≠ 0) ∧
    (∀ x : ℝ, exp x = (Real.exp x : ℝ) ∧ 0 < Real.exp x ∧ ‖exp x‖ = Real.exp x) := by
  have key : ∀ z : ℂ, ‖exp z‖ = 1 ↔ z.re = 0 := fun z => by
    rw [norm_exp, Real.exp_eq_one_iff]
  have n1 : Real.exp 1 ≠ 1 := fun h => one_ne_zero (Real.exp_eq_one_iff 1 |>.1 h)
  have l1 : ‖exp 1‖ = Real.exp 1 := by rw [norm_exp, one_re]
  have hp : exp (I * Real.pi) = -1 := by rw [mul_comm, exp_pi_mul_I]
  have hp0 : I * Real.pi ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  have bad : ∀ s : Set ℂ, (1 : ℂ) ∈ s → {z : ℂ | ‖exp z‖ = 1} ≠ s := by
    rintro s h rfl
    exact n1 (l1.symm.trans h)
  refine ⟨Set.ext key, ⟨bad _ norm_one, fun h => hp0 ?_, bad _ one_im⟩, fun x y => ?_,
    Real.exp_eq_one_iff, ⟨norm_one, l1, n1⟩, ⟨exp_zero, hp, by simp, hp0⟩,
    fun x => ⟨(ofReal_exp x).symm, Real.exp_pos x, ?_⟩⟩
  · have : I * Real.pi ∈ {z : ℂ | ‖exp z‖ = 1} := (key _).2 (by simp)
    rwa [h] at this
  · rw [norm_exp]; simp
  · rw [norm_exp, ofReal_re]

/-- `all-logarithms`: `eᶻ = -e` holds for `1 + iπ` and for `1 - iπ`, and not for `-1` or `1 + 2πi`.
The solutions are exactly the numbers with the real part `1` whose imaginary part is an odd multiple
of `π`. The notes: `e⁻¹ = 1/e` is positive; `1 + 2πi` has the value `e`, which has the right length
and is not `-e`. Also proved: the length of `eᶻ` is `e` exactly for `re z = 1`. -/
theorem all_logarithms (e : ℝ) (he : e = Real.exp 1) :
    (exp (1 + I * Real.pi) = -e ∧ exp (1 - I * Real.pi) = -e ∧ exp (-1) ≠ -e ∧
      exp (1 + 2 * Real.pi * I) ≠ -e) ∧
    (∀ z : ℂ, exp z = -e ↔ z.re = 1 ∧ ∃ k : ℤ, Odd k ∧ z.im = k * Real.pi) ∧
    (∀ z : ℂ, ‖exp z‖ = e ↔ z.re = 1) ∧
    (exp (-1) = (1 / e : ℝ) ∧ 0 < 1 / e) ∧
    (exp (1 + 2 * Real.pi * I) = e ∧ ‖exp (1 + 2 * Real.pi * I)‖ = ‖(-e : ℂ)‖ ∧
      (e : ℂ) ≠ -e) := by
  have pe : 0 < e := he ▸ Real.exp_pos 1
  have ce : (e : ℂ) = exp 1 := by rw [he, ofReal_exp, ofReal_one]
  have ne : (e : ℂ) ≠ -e := by
    intro h
    have := congrArg re h
    simp at this
    linarith
  have key : ∀ z : ℂ, exp z = -e ↔ z.re = 1 ∧ ∃ k : ℤ, Odd k ∧ z.im = k * Real.pi := fun z => by
    have h1 : (-e : ℂ) = exp (1 + Real.pi * I) := by rw [exp_add, exp_pi_mul_I, ce]; ring
    rw [h1, exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨by simp, 2 * n + 1, ⟨n, rfl⟩, ?_⟩
      simp
      ring
    · rintro ⟨hr, k, ⟨n, rfl⟩, hi⟩
      refine ⟨n, Complex.ext (by simp [hr]) ?_⟩
      rw [hi]
      simp
      ring
  have v : exp (1 + 2 * Real.pi * I) = e := by rw [exp_add, exp_two_pi_mul_I, ce, mul_one]
  have m : exp (-1) = (1 / e : ℝ) := by
    rw [exp_neg, ← ce]; push_cast; rw [one_div]
  refine ⟨⟨(key _).2 ⟨by simp, 1, odd_one, by simp⟩, (key _).2 ⟨by simp, -1, by decide, by simp⟩,
    fun h => ?_, by rw [v]; exact ne⟩, key, fun z => ?_, ⟨m, by positivity⟩, v, ?_, ne⟩
  · have := ((key _).1 h).1
    norm_num at this
  · rw [norm_exp, he, Real.exp_eq_exp]
  · rw [v, norm_neg]

end Arche.Drills.Items.ImaginaryInterest
