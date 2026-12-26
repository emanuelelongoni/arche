import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.Int

set_option autoImplicit false

namespace Arche.Developments.WhoPays.Claim5

/-!
Certificate for the claim `m5` of `dev.nt.places.approximation.who-pays`, stated in the problem
"A sum that is never whole".

`padicNorm 2 x` is the size of the fraction `x` at 2.
-/

/-- The claim `m5`. For `n ≥ 2` let `2 ^ k` be the largest power of 2 with `2 ^ k ≤ n`. Then the sum
of `1 / i` for `i` from 1 to `n` has the size `2 ^ k ≥ 2` at 2, and it is not an integer. -/
theorem certificate (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ^ k ≤ n) (hmax : ∀ j, 2 ^ j ≤ n → j ≤ k) :
    padicNorm 2 (∑ i ∈ Finset.Icc 1 n, 1 / (i : ℚ)) = 2 ^ k ∧
    (2 : ℚ) ≤ 2 ^ k ∧
    ¬ ∃ z : ℤ, (z : ℚ) = ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℚ) := by
  have hsum : ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℚ) = harmonic n := by
    simp only [harmonic_eq_sum_Icc, one_div]
  have hlog : Nat.log 2 n = k :=
    le_antisymm (hmax _ (Nat.pow_log_le_self 2 (by omega))) (Nat.le_log_of_pow_le one_lt_two hk)
  have hnorm : padicNorm 2 (harmonic n) = 2 ^ k := by
    rw [padicNorm.eq_zpow_of_ne_zero (harmonic_pos (by omega)).ne', padicValRat_two_harmonic,
      neg_neg, zpow_natCast, hlog, Nat.cast_two]
  have h1 : 1 ≤ k := hmax 1 (by omega)
  have h2 : (2 : ℚ) ≤ 2 ^ k := le_self_pow₀ one_le_two (by omega)
  rw [hsum]
  refine ⟨hnorm, h2, ?_⟩
  rintro ⟨z, hz⟩
  have := padicNorm.of_int (p := 2) z
  rw [hz, hnorm] at this
  linarith

end Arche.Developments.WhoPays.Claim5
