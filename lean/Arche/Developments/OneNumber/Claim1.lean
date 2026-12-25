import Arche.Lessons.Category.PairingSchemes

set_option autoImplicit false

namespace Arche.Developments.OneNumber.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.pairing.cantor.one-number-two-answers`, stated in "Along the
diagonals". `cantor m n` is `((m + n)² + 3m + n)/2` and `triangle d` is `d(d + 1)/2`, both with the
division of natural numbers. The first two clauses say that these divisions leave no remainder.
-/

open Arche.Lessons.Category.PairingSchemes (cantor triangle cantorScheme)

/-- Twice the triangular number `d(d + 1)/2` is `d(d + 1)`. -/
theorem two_triangle (d : ℕ) : 2 * triangle d = d * (d + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd

/-- The next diagonal begins directly after the last number of this one. -/
theorem triangle_succ (d : ℕ) : triangle (d + 1) = triangle d + d + 1 := by
  have a := two_triangle d
  have b := two_triangle (d + 1)
  have c : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
  omega

/-- `c(m, n) = d(d + 1)/2 + m` for `d = m + n`. -/
theorem cantor_eq (m n : ℕ) : cantor m n = triangle (m + n) + m := cantorScheme.2.1 m n

/-- Different pairs have different numbers. -/
theorem cantor_inj {m n m' n' : ℕ} (h : cantor m n = cantor m' n') : m = m' ∧ n = n' :=
  Prod.ext_iff.1 ((cantorScheme.2.2.1 (cantor m' n')).unique (y₁ := (m, n)) (y₂ := (m', n')) h rfl)

/-- The claim `m1`. -/
theorem certificate :
    -- both divisions by 2 are exact, so the results are natural numbers
    (∀ m n, 2 * cantor m n = (m + n) ^ 2 + 3 * m + n) ∧
    (∀ d, 2 * triangle d = d * (d + 1)) ∧
    -- the formula with `d = m + n`
    (∀ m n, cantor m n = triangle (m + n) + m) ∧
    -- on the diagonal `d` the number `m` runs through `0, …, d`, and the results are the `d + 1`
    -- consecutive numbers from `d(d + 1)/2` on, each for one pair
    (∀ d, Set.BijOn (fun p : ℕ × ℕ => cantor p.1 p.2) {p | p.1 + p.2 = d}
      (Set.Ico (triangle d) (triangle d + (d + 1)))) ∧
    -- the next diagonal begins directly after the last of them
    (∀ d, triangle (d + 1) = triangle d + d + 1) ∧ triangle 0 = 0 ∧
    -- the pairs with the numbers 17 and 12
    (∀ m n, cantor m n = 17 ↔ (m, n) = (2, 3)) ∧
    (∀ m n, cantor m n = 12 ↔ (m, n) = (2, 2)) := by
  refine ⟨cantorScheme.1, two_triangle, cantor_eq, fun d => ⟨?_, ?_, ?_⟩, triangle_succ, rfl,
    fun m n => ⟨fun h => ?_, ?_⟩, fun m n => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨m, n⟩ (rfl : m + n = d)
    simp only [cantor_eq, Set.mem_Ico]
    omega
  · rintro ⟨m, n⟩ _ ⟨m', n'⟩ _ h
    exact Prod.ext_iff.2 (cantor_inj h)
  · rintro N ⟨low, high⟩
    refine ⟨(N - triangle d, d - (N - triangle d)), ?_, ?_⟩
    · change N - triangle d + (d - (N - triangle d)) = d
      omega
    · change cantor (N - triangle d) (d - (N - triangle d)) = N
      rw [cantor_eq, Nat.add_sub_cancel' (by omega)]
      omega
  · exact Prod.ext_iff.2 (cantor_inj (h.trans (by decide : 17 = cantor 2 3)))
  · rintro ⟨⟩
    decide
  · exact Prod.ext_iff.2 (cantor_inj (h.trans (by decide : 12 = cantor 2 2)))
  · rintro ⟨⟩
    decide

end Arche.Developments.OneNumber.Claim1
