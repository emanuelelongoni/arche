import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtWholePowersWhichNumbersAreWhole1.Power

/-- The trace and product determine the recurrence for the power sums.
In the reverse direction it suffices to inspect exponents 1, 2 and 4. -/
lemma sums (x y : ℝ) :
    ((∃ t : ℤ, x + y = t) ∧ ∃ n : ℤ, x * y = n) ↔
      ∀ k : ℕ, 1 ≤ k → ∃ z : ℤ, x^k + y^k = z := by
  constructor
  · rintro ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ k _
    have pair (j : ℕ) : (∃ z : ℤ, x^j + y^j = z) ∧
        ∃ w : ℤ, x^(j+1) + y^(j+1) = w := by
      induction j with
      | zero => exact ⟨⟨2, by norm_num⟩, ⟨t, by simpa using ht⟩⟩
      | succ j ih =>
        obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := ih
        refine ⟨⟨w, hw⟩, t*w - n*z, ?_⟩
        push_cast
        rw [← ht, ← hn, ← hw, ← hz]
        ring
    exact (pair k).1
  · intro h
    obtain ⟨t, ht⟩ := h 1 le_rfl
    simp only [pow_one] at ht
    obtain ⟨u, hu⟩ := h 2 (by decide)
    obtain ⟨v, hv⟩ := h 4 (by decide)
    have twice : ((t^2 - u : ℤ) : ℝ) = 2 * (x * y) := by
      push_cast
      rw [← ht, ← hu]
      ring
    have even : (2 : ℤ) ∣ (t^2 - u)^2 := by
      refine ⟨u^2 - v, ?_⟩
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_pow, twice]
      push_cast
      rw [← hu, ← hv]
      ring
    obtain ⟨n, hn⟩ := Int.prime_two.dvd_of_dvd_pow even
    refine ⟨⟨t, ht⟩, n, ?_⟩
    rw [hn] at twice
    push_cast at twice
    linarith

end Arche.Lessons.Astra.ClaimsDevNtWholePowersWhichNumbersAreWhole1.Power
