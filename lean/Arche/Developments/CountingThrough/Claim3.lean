import Arche.Lessons.Category.EndsExamples
import Mathlib.Algebra.CharP.Defs

set_option autoImplicit false

namespace Arche.Developments.CountingThrough.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.quotients.initial-iso.counting-through-everything`, stated in
"An end among the rings". Rings have a 1 and need not be commutative; homomorphisms send 1 to 1.
`n • (1 : R)` is the `n · 1_R` of the text.
-/

universe u v

/-- Claim `m3`. The integers `n` with `n · 1_R = 0` are the multiples of one of them, `d ≥ 0`. If `d` is not
`0`, it is the least positive number of ones with the sum `0`; if `d = 0`, no positive number of ones has
the sum `0`. If `1 = 0` in `R` and there is a homomorphism from `R` to `S`, then `1 = 0` in `S`. -/
theorem certificate :
    (∀ (R : Type u) [Ring R], ∃ d : ℕ, (∀ n : ℤ, n • (1 : R) = 0 ↔ (d : ℤ) ∣ n) ∧
      (d ≠ 0 → IsLeast {n : ℕ | 0 < n ∧ n • (1 : R) = 0} d) ∧
      (d = 0 → ∀ n : ℕ, 0 < n → n • (1 : R) ≠ 0)) ∧
    ∀ (R : Type u) (S : Type v) [Ring R] [Ring S], (R →+* S) → (1 : R) = 0 → (1 : S) = 0 := by
  refine ⟨fun R _ => ?_, fun R S _ _ f => Arche.Lessons.Category.EndsExamples.carryRing f⟩
  obtain ⟨d, _⟩ := CharP.exists R
  have nat (n : ℕ) : n • (1 : R) = 0 ↔ d ∣ n := by rw [nsmul_one, CharP.cast_eq_zero_iff R d]
  refine ⟨d, fun n => by rw [zsmul_one, CharP.intCast_eq_zero_iff R d], fun h => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact Nat.pos_of_ne_zero h
  · exact (nat d).mpr dvd_rfl
  · exact fun n hn => Nat.le_of_dvd hn.1 ((nat n).mp hn.2)
  · rintro rfl n hn h
    exact hn.ne' (zero_dvd_iff.mp ((nat n).mp h))

end Arche.Developments.CountingThrough.Claim3
