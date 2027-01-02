import Arche.Lessons.Next.N1Cancel.Rectangular

set_option autoImplicit false

namespace Arche.Developments.AHundredRows.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.cancel.rectangular.a-hundred-rows`, stated in the
opening and in the section "A series that means nothing".

`J n` is the `n` by `n` matrix over the rational numbers with all entries `1`.
-/

open Matrix Finset Arche.Lessons.Next.N1Cancel.Rectangular

/-- The claim `m1`. -/
theorem certificate :
    -- `J` has all entries `1`, and `1 + J` has `2` on the diagonal and `1` everywhere else
    (∀ (n : ℕ) (i j : Fin n), J n i j = 1 ∧ (1 + J n) i j = if i = j then 2 else 1) ∧
    -- `J² = nJ`, and the two matrices are inverse to each other on both sides
    (∀ n : ℕ, 1 ≤ n → J n * J n = (n : ℚ) • J n ∧
      (1 + J n) * (1 - (1 / ((n : ℚ) + 1)) • J n) = 1 ∧
      (1 - (1 / ((n : ℚ) + 1)) • J n) * (1 + J n) = 1) ∧
    -- the entries of the inverse for a hundred rows
    (∀ i j : Fin 100, (1 + J 100)⁻¹ i j = if i = j then 100 / 101 else -(1 / 101)) ∧
    -- the two sums of the opening
    ((2 : ℚ) * (100 / 101) - 99 * (1 / 101) = 1 ∧
      (100 / 101 : ℚ) - 2 * (1 / 101) - 98 * (1 / 101) = 0) ∧
    -- the partial sums of the series of matrices: what stands with `J` is `1 - n + n² - ⋯`
    (∀ n K : ℕ, ∑ k ∈ range (K + 1), (-J n) ^ k = 1 - (∑ k ∈ range K, (-(n : ℚ)) ^ k) • J n) ∧
    -- for `n ≥ 2` the partial sums of `1 - n + n² - ⋯` leave every bound, with changing signs
    (∀ n : ℕ, 2 ≤ n → (∀ B : ℚ, ∃ K₀, ∀ K ≥ K₀, B < |∑ k ∈ range K, (-(n : ℚ)) ^ k|) ∧
      ∀ m, 0 < ∑ k ∈ range (2 * m + 1), (-(n : ℚ)) ^ k ∧
        ∑ k ∈ range (2 * m + 2), (-(n : ℚ)) ^ k < 0) := by
  refine ⟨fun n i j => ⟨rfl, ?_⟩, fun n hn => ?_, fun i j => ?_, by norm_num, partial_sum,
    fun n hn => ⟨unbounded n hn, changing_signs n hn⟩⟩
  · rw [← M_eq]; rfl
  · obtain ⟨-, -, -, ⟨p, q⟩, -, ⟨s, -⟩, -⟩ := hundred n hn
    rw [M_eq] at p q
    exact ⟨s, p, q⟩
  · obtain ⟨-, -, -, ⟨p, -⟩, e, -⟩ := hundred 100 (by norm_num)
    rw [M_eq] at p
    rw [Matrix.inv_eq_right_inv p]
    exact e i j

end Arche.Developments.AHundredRows.Claim1
