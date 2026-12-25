import Arche.Lessons.First.W8Whole.NormOfPrime

set_option autoImplicit false

namespace Arche.Developments.NoNumberToDivide.Claim4

/-!
Certificate for the claim `m4` of `dev.nt.whole.splitting.no-number-to-divide`, stated in the pause on
`3`, `7` and `29`.

`K` is the field `ℚ(√-5)`: `⟨x, y⟩` is the number `x + y √-5` with rational `x, y`. `𝓞 K` is its ring
of integers and `θ` is `√-5` in it.
-/

open NumberField Ideal
open Arche.Lessons.First.W8Whole NormOfPrime CubicSplitting

/-- If `r² + 5` is a multiple of `p` and `r`, `-r` are different modulo `p`, then `(p)` is a product of
two different prime ideals. -/
theorem split_of_root (p : ℕ) [Fact p.Prime] (r k : ℤ) (h : r ^ 2 + 5 = p * k)
    (ne : ((-r : ℤ) : ZMod p) ≠ (r : ℤ)) :
    ∃ P Q : Ideal (𝓞 K), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ span {(p : 𝓞 K)} = P * Q := by
  obtain ⟨e, pr, inj, -, -⟩ := split_at p r k h ne
  exact ⟨_, _, (pr 0).1, (pr 1).1, fun e => absurd (inj (a₁ := 0) (a₂ := 1) e) (by decide),
    by simpa using e⟩

theorem norm_eq (a b : ℤ) : Algebra.norm ℤ (a + b * θ : 𝓞 K) = a ^ 2 + 5 * b ^ 2 := by
  rw [← el_eq, norm_el]

lemma residues : ((-1 : ℤ) : ZMod 3) ≠ (1 : ℤ) ∧ ((-3 : ℤ) : ZMod 7) ≠ (3 : ℤ) ∧
    ((-13 : ℤ) : ZMod 29) ≠ (13 : ℤ) := by decide

/-- `a² + 5b²` is neither `3` nor `7`. -/
theorem no_value (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 3 ∧ a ^ 2 + 5 * b ^ 2 ≠ 7 := by
  constructor <;> intro h <;>
  · have a1 : a ≤ 2 := by nlinarith [sq_nonneg b]
    have a2 : -2 ≤ a := by nlinarith [sq_nonneg b]
    have b1 : b ≤ 1 := by nlinarith [sq_nonneg a]
    have b2 : -1 ≤ b := by nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> omega

/-- The claim `m4`. -/
theorem certificate :
    -- the ring `𝓞 K` of integers of `ℚ(√-5)` is the ring `R` of all `a + bs` with `s² = -5`
    (Module.finrank ℚ K = 2 ∧ θ ^ 2 = -5 ∧ algebraMap (𝓞 K) K θ = ⟨0, 1⟩ ∧
      (∀ z : K, IsIntegral ℤ z ↔ ∃ a b : ℤ, z = ⟨a, b⟩) ∧
      (∀ z : 𝓞 K, ∃! c : ℤ × ℤ, z = c.1 + c.2 * θ)) ∧
    -- for `p = 3, 7, 29` the ideal `(p)` is a product of two different prime ideals
    (∀ p ∈ ({3, 7, 29} : Set ℕ), ∃ P Q : Ideal (𝓞 K),
      P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ span {(p : 𝓞 K)} = P * Q) ∧
    -- the norm of `a + bs` is `a² + 5b²`
    (∀ a b : ℤ, Algebra.norm ℤ (a + b * θ : 𝓞 K) = a ^ 2 + 5 * b ^ 2) ∧
    -- `29` is the norm of `3 + 2s`
    ((29 : ℤ) = 3 ^ 2 + 5 * 2 ^ 2 ∧ Algebra.norm ℤ (3 + 2 * θ : 𝓞 K) = 29) ∧
    -- no element has the norm `3` or `7`
    (∀ z : 𝓞 K, Algebra.norm ℤ z ≠ 3 ∧ Algebra.norm ℤ z ≠ 7) := by
  refine ⟨⟨degree_two, θ_sq, by rw [θ, coe_el, Int.cast_zero, Int.cast_one],
    integral_iff, fun z => ?_⟩, ?_, norm_eq,
    ⟨by norm_num, ?_⟩, fun z => ?_⟩
  · obtain ⟨a, b, rfl⟩ := el_surj z
    refine ⟨(a, b), el_eq a b, ?_⟩
    rintro ⟨x, y⟩ h
    rw [← el_eq] at h
    have h := congrArg (algebraMap (𝓞 K) K) h
    rw [coe_el, coe_el] at h
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    dsimp only at h1 h2
    exact Prod.ext (by exact_mod_cast h1.symm) (by exact_mod_cast h2.symm)
  · rintro p (rfl | rfl | rfl)
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact split_of_root 3 1 2 (by norm_num) residues.1
    · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      exact split_of_root 7 3 2 (by norm_num) residues.2.1
    · have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
      exact split_of_root 29 13 6 (by norm_num) residues.2.2
  · have := norm_eq 3 2
    norm_num at this
    exact this
  · obtain ⟨a, b, rfl⟩ := el_surj z
    rw [norm_el]
    exact no_value a b

end Arche.Developments.NoNumberToDivide.Claim4
