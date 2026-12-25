import Arche.Lessons.Characters.Integers
import Mathlib.Tactic.NormNum.IsSquare

set_option autoImplicit false

namespace Arche.Developments.WhichNumbersAreWhole.Claim5

/-!
Certificate for the claim `m5` of `dev.nt.whole.powers.which-numbers-are-whole`, stated in the
pause on `(1 + √d)/2`.

`IsIntegral ℤ α` says that `α` is a root of a polynomial with integer coefficients and leading
coefficient 1. A complex square root of `d` is any complex number `s` with `s² = d`.
-/

/-- The equivalence. It does not need that `d` is not a square. -/
theorem half_whole {d : ℤ} {s : ℂ} (hs : s ^ 2 = d) : IsIntegral ℤ ((1 + s) / 2) ↔ 4 ∣ d - 1 := by
  constructor
  · intro h
    -- `α (1 - α) = (1 - d)/4`
    have h1 : IsIntegral ℤ ((((1 - d) / 4 : ℚ)) : ℂ) := by
      convert h.mul (isIntegral_one.sub h) using 1
      push_cast
      linear_combination (1 / 4 : ℂ) * hs
    obtain ⟨m, hm⟩ := Arche.Lessons.Characters.Integers.integers.2.2 _ h1
    have h2 : (4 * m : ℚ) = 1 - d := by rw [hm]; ring
    have h3 : 4 * m = 1 - d := by exact_mod_cast h2
    omega
  · rintro ⟨m, hm⟩
    have h2 : (d : ℂ) - 1 = 4 * m := by exact_mod_cast hm
    refine ⟨.X ^ 2 - .X - .C m, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      algebraMap_int_eq, Int.coe_castRingHom]
    linear_combination (1 / 4 : ℂ) * hs + (1 / 4 : ℂ) * h2

/-- The claim `m5`. -/
theorem certificate :
    -- for an integer `d` that is not a square, and each of its complex square roots
    (∀ d : ℤ, ¬ IsSquare d → ∀ s : ℂ, s ^ 2 = d → (IsIntegral ℤ ((1 + s) / 2) ↔ 4 ∣ d - 1)) ∧
    -- 5, 13, 17, -3, -7 are not squares, and for them the number is whole
    (∀ d ∈ ({5, 13, 17, -3, -7} : Finset ℤ), ¬ IsSquare d ∧
      ∀ s : ℂ, s ^ 2 = d → IsIntegral ℤ ((1 + s) / 2)) ∧
    -- 3 and 7 are not squares, and for them the number is not whole
    (∀ d ∈ ({3, 7} : Finset ℤ), ¬ IsSquare d ∧
      ∀ s : ℂ, s ^ 2 = d → ¬ IsIntegral ℤ ((1 + s) / 2)) := by
  refine ⟨fun d _ s hs => half_whole hs, fun d hd => ?_, fun d hd => ?_⟩
  · refine ⟨?_, fun s hs => (half_whole hs).2 ?_⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd <;>
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · refine ⟨?_, fun s hs => fun h => absurd ((half_whole hs).1 h) ?_⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd <;>
      rcases hd with rfl | rfl <;> norm_num

end Arche.Developments.WhichNumbersAreWhole.Claim5
