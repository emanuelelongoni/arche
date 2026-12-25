import Arche.Lessons.QuadraticIdeals.Integers

set_option autoImplicit false

namespace Arche.Developments.WhichNumbersAreWhole.Claim7

/-!
Certificate for the claim `m7` of `dev.nt.whole.powers.which-numbers-are-whole`, stated in the
section "What one does not see".

`IsIntegral ℤ α` says that `α` is a root of a polynomial with integer coefficients and leading
coefficient 1. The criterion for the numbers `x + y√d` is taken over from the certificate of
`nt.ideals.integers.proof`, where the field is written with pairs `(x, y)`.
-/

open Arche.Lessons.QuadraticIdeals.Integers (K criterion traceNorm)

/-- An integer `d ≠ 1` that no square of an integer greater than 1 divides is not the square of a
rational number. -/
theorem not_rat_sq {d : ℤ} (sf : ∀ n : ℤ, 1 < n → ¬ n ^ 2 ∣ d) (h1 : d ≠ 1) (q : ℚ) :
    q ^ 2 ≠ d := by
  intro h
  have hs : IsSquare d := Rat.isSquare_intCast_iff.1 ⟨q, by rw [← h, sq]⟩
  obtain ⟨n, rfl⟩ := hs
  rcases lt_or_ge 1 |n| with hn | hn
  · exact sf _ hn (by rw [sq_abs, sq])
  · obtain ⟨h2, h3⟩ := abs_le.1 hn
    interval_cases n
    · exact h1 (by norm_num)
    · exact sf 2 (by norm_num) (by norm_num)
    · exact h1 (by norm_num)

/-- The numbers `x + y s` with rational `x`, `y` and `s² = d` that are whole. -/
theorem quadratic {d : ℤ} (sf : ∀ n : ℤ, 1 < n → ¬ n ^ 2 ∣ d) (h1 : d ≠ 1) {s : ℂ}
    (hs : s ^ 2 = d) (x y : ℚ) :
    IsIntegral ℤ ((x : ℂ) + y * s) ↔
      (∃ u : ℤ, 2 * x = u) ∧ ∃ n : ℤ, x ^ 2 - d * y ^ 2 = n := by
  let f : K d →ₐ[ℚ] ℂ := QuadraticAlgebra.lift ⟨s, by simp [← hs, sq, Algebra.smul_def]⟩
  have hf (z : K d) : f z = (z.re : ℂ) + z.im * s := by
    simp [f, QuadraticAlgebra.lift, Algebra.smul_def]
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [hf] at hz
    have him : z.im = 0 := by
      by_contra hne
      have hc : (z.im : ℂ) ≠ 0 := by exact_mod_cast hne
      apply not_rat_sq sf h1 (z.re / z.im)
      have h2 : ((z.re / z.im : ℚ) : ℂ) = -s := by
        push_cast
        rw [div_eq_iff hc]
        linear_combination hz
      have h3 : (((z.re / z.im) ^ 2 : ℚ) : ℂ) = ((d : ℚ) : ℂ) := by
        rw [Rat.cast_pow, h2, neg_sq, hs]
        norm_cast
      exact_mod_cast h3
    rw [him] at hz
    have hre : z.re = 0 := by simpa using hz
    exact QuadraticAlgebra.ext hre him
  have h := isIntegral_algHom_iff (f.restrictScalars ℤ) inj (x := (⟨x, y⟩ : K d))
  rw [AlgHom.restrictScalars_apply, hf] at h
  rw [h, traceNorm]
  exact ⟨fun ⟨u, n, hu, hn⟩ => ⟨⟨u, hu⟩, n, hn⟩, fun ⟨⟨u, hu⟩, n, hn⟩ => ⟨u, n, hu, hn⟩⟩

/-- The claim `m7`. -/
theorem certificate :
    -- there is exactly one real cube root of 10, and for it, with `α = (1 + θ + θ²)/3`:
    (∃! θ : ℝ, θ ^ 3 = 10) ∧
    (∀ θ : ℝ, θ ^ 3 = 10 → ∀ α : ℝ, α = (1 + θ + θ ^ 2) / 3 →
      -- `α ≠ 0`, `θ = 1 + 3/α` and `α³ - α² - 3α - 3 = 0`
      α ≠ 0 ∧ θ = 1 + 3 / α ∧ α ^ 3 - α ^ 2 - 3 * α - 3 = 0 ∧
      -- so `α` is whole
      IsIntegral ℤ α) ∧
    -- `d ≠ 1` is not divisible by the square of an integer greater than 1, `s² = d`, and `x`, `y`
    -- are rational: `x + y s` is whole if and only if `2x` and `x² - d y²` are integers
    (∀ d : ℤ, (∀ n : ℤ, 1 < n → ¬ n ^ 2 ∣ d) → d ≠ 1 → ∀ s : ℂ, s ^ 2 = d → ∀ x y : ℚ,
      IsIntegral ℤ ((x : ℂ) + y * s) ↔
        (∃ u : ℤ, 2 * x = u) ∧ ∃ n : ℤ, x ^ 2 - d * y ^ 2 = n) := by
  refine ⟨?_, ?_, fun d sf h1 s hs x y => quadratic sf h1 hs x y⟩
  · refine ⟨(10 : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num), ?_⟩
    intro t ht
    refine (Odd.strictMono_pow (by decide : Odd 3)).injective ?_
    rw [ht, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)]
  · rintro θ hθ α rfl
    have hne : (1 + θ + θ ^ 2) / 3 ≠ 0 := by nlinarith [sq_nonneg (θ + 1 / 2)]
    have heq : ((1 + θ + θ ^ 2) / 3) ^ 3 - ((1 + θ + θ ^ 2) / 3) ^ 2 - 3 * ((1 + θ + θ ^ 2) / 3)
        - 3 = 0 := by
      linear_combination ((θ ^ 3 + 3 * θ ^ 2 + 3 * θ + 11) / 27) * hθ
    refine ⟨hne, ?_, heq, ?_⟩
    · have h : (1 + θ + θ ^ 2) / 3 * (3 / ((1 + θ + θ ^ 2) / 3)) = 3 := mul_div_cancel₀ _ hne
      apply mul_left_cancel₀ hne
      linear_combination hθ / 3 - h
    · refine ⟨.X ^ 3 - .X ^ 2 - 3 * .X - 3, by monicity!, ?_⟩
      simpa [Polynomial.eval₂_sub, Polynomial.eval₂_mul] using heq

end Arche.Developments.WhichNumbersAreWhole.Claim7
