import Arche.Lessons.Rings.GaussianSplitting
import Arche.Lessons.SumsOfSquares.Thue

set_option autoImplicit false

namespace Arche.Developments.WhenIIsAdmitted.Claim4

/-!
Certificate for the claim `m4` of `dev.nt.whole.gaussian-table.when-i-is-admitted`, stated in the
section "Who can be split?".

All congruences are congruences of integers. The small pair comes from Thue's lemma, which
`Arche.Lessons.SumsOfSquares.Thue` proves by counting the pairs.
-/

/-- If `a² ≡ -1` and `x ≡ ay` modulo `p`, then `p` divides `x² + y²`. -/
theorem multiple {p a x y : ℤ} (ha : a ^ 2 ≡ -1 [ZMOD p]) (h : x ≡ a * y [ZMOD p]) :
    p ∣ x ^ 2 + y ^ 2 := by
  obtain ⟨s, hs⟩ := ha.dvd
  obtain ⟨t, ht⟩ := h.dvd
  exact ⟨-y ^ 2 * s - (a * y + x) * t, by linear_combination -y ^ 2 * hs - (a * y + x) * ht⟩

/-- A small pair: among the pairs with `x ≡ ay` there is one with `x² + y² = p`. -/
theorem small {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ^ 2 ≡ -1 [ZMOD p]) :
    ∃ x y : ℤ, x ≡ a * y [ZMOD p] ∧ x ^ 2 + y ^ 2 = p := by
  obtain ⟨x, y, ne, h, hx, hy⟩ := Arche.Lessons.SumsOfSquares.Thue.thue p hp.one_le a
  have c : x ≡ a * y [ZMOD p] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact h)
  refine ⟨x, y, c, ?_⟩
  have no : x ^ 2 ≠ p := fun e =>
    (Nat.prime_iff_prime_int.mp hp).irreducible.not_isSquare ⟨x, by rw [← e, sq]⟩
  have lt : x ^ 2 < p := lt_of_le_of_ne hx no
  have pos : 0 < x ^ 2 + y ^ 2 := by
    rcases ne with n | n
    · have := pow_pos (abs_pos.mpr n) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
    · have := pow_pos (abs_pos.mpr n) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]
  obtain ⟨k, hk⟩ := multiple ha c
  have p0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have k0 : 0 < k := pos_of_mul_pos_right (hk ▸ pos) p0.le
  have k2 : k < 2 := lt_of_mul_lt_mul_left (by linarith : (p : ℤ) * k < p * 2) p0.le
  rw [hk, show k = 1 by omega, mul_one]

/-- The pairs with `x ≡ 5y` modulo `13` on the circle `x² + y² = 13`. -/
theorem circle : {q : ℤ × ℤ | q.1 ≡ 5 * q.2 [ZMOD 13] ∧ q.1 ^ 2 + q.2 ^ 2 = 13} =
    ({(2, 3), (-2, -3), (3, -2), (-3, 2)} : Finset (ℤ × ℤ)) := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h, e⟩
    have := abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y] : x ^ 2 ≤ 4 ^ 2) (by norm_num))
    have := abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x] : y ^ 2 ≤ 4 ^ 2) (by norm_num))
    obtain ⟨x0, x1⟩ := ‹-4 ≤ x ∧ x ≤ 4›
    obtain ⟨y0, y1⟩ := ‹-4 ≤ y ∧ y ≤ 4›
    unfold Int.ModEq at h
    interval_cases x <;> interval_cases y <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by decide, by norm_num⟩

/-- The claim `m4`. -/
theorem certificate :
    -- for a prime number `p = 4k + 1` the square of `((p - 1) / 2)!` is congruent to `-1`
    (∀ p k : ℕ, p.Prime → p = 4 * k + 1 → (((p - 1) / 2).factorial : ℤ) ^ 2 ≡ -1 [ZMOD p]) ∧
    -- if `a² ≡ -1` and `x ≡ ay`, then `p` divides `x² + y²` (for this `p` may be any integer)
    (∀ p a x y : ℤ, a ^ 2 ≡ -1 [ZMOD p] → x ≡ a * y [ZMOD p] → p ∣ x ^ 2 + y ^ 2) ∧
    -- for every prime number `p` with a root `a` of `-1` some pair with `x ≡ ay` has the sum `p`
    (∀ p : ℕ, p.Prime → ∀ a : ℤ, a ^ 2 ≡ -1 [ZMOD p] →
      ∃ x y : ℤ, x ≡ a * y [ZMOD p] ∧ x ^ 2 + y ^ 2 = p) ∧
    -- the example `p = 13`
    (Nat.factorial 6 = 720 ∧ (720 : ℤ) ≡ 5 [ZMOD 13] ∧ (5 : ℤ) ^ 2 ≡ -1 [ZMOD 13]) ∧
    -- exactly four pairs with `x ≡ 5y` modulo `13` have `x² + y² = 13`
    {q : ℤ × ℤ | q.1 ≡ 5 * q.2 [ZMOD 13] ∧ q.1 ^ 2 + q.2 ^ 2 = 13}.ncard = 4 := by
  refine ⟨fun p k hp e => ?_, fun _ _ _ _ => multiple, fun p hp a => small hp,
    ⟨by decide, by decide, by decide⟩, ?_⟩
  · obtain ⟨c, hc⟩ := Arche.Gauss.half hp (by omega)
    refine (Int.modEq_iff_dvd.mpr ⟨c, ?_⟩).symm
    have := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at this ⊢
    linear_combination this
  · rw [circle, Set.ncard_coe_finset]
    decide

end Arche.Developments.WhenIIsAdmitted.Claim4
