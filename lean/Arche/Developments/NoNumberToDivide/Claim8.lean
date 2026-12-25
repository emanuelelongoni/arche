import Arche.Developments.NoNumberToDivide.Claim2
import Arche.Developments.NoNumberToDivide.Claim4

set_option autoImplicit false

namespace Arche.Developments.NoNumberToDivide.Claim8

/-!
Certificate for the claim `m8` of `dev.nt.whole.splitting.no-number-to-divide`, stated in the margin
note "In a larger field".

`R` is the ring of all `a + b s` with `s ^ 2 = -5` and `P` its ideal `(3, 1 + 2 s)`. A complex number
`σ` with `σ ^ 2 = -5` turns `R` into the ring of the complex numbers `a + b σ`. An algebraic integer is
a complex number `z` with `IsIntegral ℤ z`.
-/

open Ideal Claim1 Claim2
open Arche.Lessons.First.W8Whole

/-- `a + b s ↦ a + b σ`. -/
noncomputable def inC (σ : ℂ) (h : σ ^ 2 = -5) : R →+* ℂ :=
  (QuadraticAlgebra.lift (a := (-5 : ℤ)) (b := 0) ⟨σ, by simp [← h, sq]⟩).toRingHom

theorem inC_apply (σ : ℂ) (h : σ ^ 2 = -5) (a b : ℤ) : inC σ h (a + b * s) = a + b * σ := by
  have : inC σ h s = σ := by simp [inC, s]
  rw [map_add, map_mul, map_intCast, map_intCast, this]

/-- The field `ℚ(√-5)` in the complex numbers. -/
noncomputable def fieldInC (σ : ℂ) (h : σ ^ 2 = -5) : NormOfPrime.K →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨σ, by simp [← h, sq]⟩

theorem fieldInC_apply (σ : ℂ) (h : σ ^ 2 = -5) (x y : ℚ) :
    fieldInC σ h ⟨x, y⟩ = x + y * σ := by
  change x • (1 : ℂ) + y • σ = _
  rw [Rat.smul_def, Rat.smul_def, mul_one]

/-- A number `x + y σ` with rational `x`, `y` is an algebraic integer exactly if `x` and `y` are
integers. -/
theorem integral_iff (σ : ℂ) (h : σ ^ 2 = -5) (x y : ℚ) :
    IsIntegral ℤ (x + y * σ : ℂ) ↔ ∃ m n : ℤ, x = m ∧ y = n := by
  rw [← fieldInC_apply σ h]
  refine (isIntegral_algHom_iff ((fieldInC σ h).restrictScalars ℤ)
    (fieldInC σ h).injective).trans ((NormOfPrime.integral_iff _).trans ?_)
  exact ⟨fun ⟨m, n, e⟩ => ⟨m, n, congrArg QuadraticAlgebra.re e, congrArg QuadraticAlgebra.im e⟩,
    fun ⟨m, n, e, e'⟩ => ⟨m, n, QuadraticAlgebra.ext e e'⟩⟩

theorem inC_injective (σ : ℂ) (h : σ ^ 2 = -5) : Function.Injective (inC σ h) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ e
  rw [mk_eq, inC_apply] at e
  have e' : fieldInC σ h ⟨a, b⟩ = fieldInC σ h 0 := by
    rw [fieldInC_apply, map_zero]; exact_mod_cast e
  have z := (fieldInC σ h).injective e'
  have z1 := congrArg QuadraticAlgebra.re z
  have z2 := congrArg QuadraticAlgebra.im z
  exact QuadraticAlgebra.ext (Int.cast_injective (α := ℚ) (z1.trans Int.cast_zero.symm))
    (Int.cast_injective (α := ℚ) (z2.trans Int.cast_zero.symm))

/-- `P ^ 2 = (2 + s)`. -/
theorem P_sq : P ^ 2 = span {2 + s} := by
  rw [sq]
  exact product ⟨2 - s, by decide⟩ ⟨4 + s, by decide⟩ ⟨4 + s, by decide⟩ ⟨-2 + 3 * s, by decide⟩
    (-1) (-s) 0 1 (by decide)

/-- The square of `(a + b σ) / ρ`, with coordinates. -/
theorem quotient_sq (σ ρ : ℂ) (h : σ ^ 2 = -5) (hρ : ρ ^ 2 = 2 + σ) (a b : ℤ) :
    ((a + b * σ) / ρ) ^ 2 = (((2 * a ^ 2 + 10 * a * b - 10 * b ^ 2) / 9 : ℚ) : ℂ) +
      (((5 * b ^ 2 + 4 * a * b - a ^ 2) / 9 : ℚ) : ℂ) * σ := by
  have e : (2 + σ) * (2 - σ) = 9 := by linear_combination -h
  have ne : 2 + σ ≠ 0 := fun z => by rw [z, zero_mul] at e; norm_num at e
  rw [div_pow, hρ, div_eq_iff ne]
  push_cast
  linear_combination (((a : ℂ) ^ 2 - 5 * b ^ 2 - 4 * a * b) / 9 + b ^ 2) * h

theorem integral_quotient (σ ρ : ℂ) (h : σ ^ 2 = -5) (hρ : ρ ^ 2 = 2 + σ) (a b : ℤ) :
    IsIntegral ℤ ((a + b * σ) / ρ) ↔ (3 : ℤ) ∣ a + b := by
  constructor
  · intro w
    have w2 := w.pow 2
    rw [quotient_sq σ ρ h hρ, integral_iff σ h] at w2
    obtain ⟨-, n, -, hn⟩ := w2
    have hn' : 5 * b ^ 2 + 4 * a * b - a ^ 2 = 9 * n := by
      have : (5 * b ^ 2 + 4 * a * b - a ^ 2 : ℚ) = 9 * n := by linear_combination 9 * hn
      exact_mod_cast this
    refine Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨2 * b ^ 2 + 2 * a * b - 3 * n, ?_⟩
    linear_combination -hn'
  · rintro ⟨k, hk⟩
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [quotient_sq σ ρ h hρ, integral_iff σ h]
    obtain rfl : a = 3 * k - b := by omega
    exact ⟨2 * k ^ 2 + 2 * k * b - 2 * b ^ 2, 2 * k * b - k ^ 2, by push_cast; ring,
      by push_cast; ring⟩

/-- The claim `m8`. -/
theorem certificate :
    -- `P ^ 2 = (2 + s)` for the ideal `P = (3, 1 + 2 s)`
    (span {3, 1 + 2 * s} : Ideal R) ^ 2 = span {2 + s} ∧
    -- for each complex number `σ` with `σ ^ 2 = -5`:
    ∀ σ : ℂ, σ ^ 2 = -5 →
      -- `R` is the ring of the complex numbers `a + b σ`
      (∃ f : R →+* ℂ, Function.Injective f ∧ (∀ a b : ℤ, f (a + b * s) = a + b * σ) ∧
        Set.range f = {z | ∃ a b : ℤ, z = a + b * σ}) ∧
      -- for each complex number `ρ` with `ρ ^ 2 = 2 + σ`:
      ∀ ρ : ℂ, ρ ^ 2 = 2 + σ →
        -- `ρ` is an algebraic integer, and not `0`
        (IsIntegral ℤ ρ ∧ ρ ≠ 0) ∧
        -- `(a + b σ) / ρ` is an algebraic integer exactly if `a + b s` lies in `P`
        ∀ a b : ℤ, IsIntegral ℤ ((a + b * σ) / ρ) ↔
          (a + b * s : R) ∈ (span {3, 1 + 2 * s} : Ideal R) := by
  refine ⟨P_sq, fun σ h => ⟨⟨inC σ h, inC_injective σ h, inC_apply σ h, ?_⟩,
    fun ρ hρ => ⟨⟨?_, ?_⟩, fun a b => ?_⟩⟩⟩
  · ext z
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a, b, by rw [mk_eq, inC_apply]⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨a + b * s, inC_apply σ h a b⟩
  · refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [hρ]
    have := (integral_iff σ h 2 1).mpr ⟨2, 1, by norm_num, by norm_num⟩
    simpa using this
  · rintro rfl
    have e : σ = -2 := by linear_combination -hρ
    rw [e] at h
    norm_num at h
  · rw [integral_quotient σ ρ h hρ, mem_P]

end Arche.Developments.NoNumberToDivide.Claim8
