import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.ConsistentChoices.Claim2

/-!
Certificate for the claim `m2` of `dev.fld.embeddings.count.consistent-choices`, stated in the
section "When roots fall together".
-/

/-- `p! = (p over k) k! (p-k)!`, and `p` divides neither `k!` nor `(p-k)!`. -/
theorem dvd_binomial {p k : ℕ} (hp : p.Prime) (h0 : 0 < k) (hk : k < p) : p ∣ p.choose k := by
  have h : p ∣ p.choose k * k.factorial * (p - k).factorial := by
    rw [Nat.choose_mul_factorial_mul_factorial hk.le]
    exact Nat.dvd_factorial hp.pos le_rfl
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact h
    · exact absurd (hp.dvd_factorial.mp h) (by omega)
  · exact absurd (hp.dvd_factorial.mp h) (by omega)

/-- Where `p = 0`, only the two outer terms of the binomial formula remain. -/
theorem add_pow_prime {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (h : (p : R) = 0)
    (x y : R) : (x + y) ^ p = x ^ p + y ^ p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [add_comm]
  · intro k hk
    obtain ⟨m, hm⟩ := dvd_binomial hp k.succ_pos (Nat.succ_lt_succ (Finset.mem_range.mp hk))
    rw [hm, Nat.cast_mul, h, zero_mul, mul_zero]

/-- The same for a difference: apply the sum to `x - y` and `y`. This includes `p = 2`. -/
theorem sub_pow_prime {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (h : (p : R) = 0)
    (x y : R) : (x - y) ^ p = x ^ p - y ^ p := by
  have := add_pow_prime hp h (x - y) y
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

/-- In a field of characteristic `p`, if `x^p = y^p`, then `(x - y)^p = 0`, and `x = y`. -/
theorem root_unique {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p] {c x y : F}
    (hx : x ^ p = c) (hy : y ^ p = c) : x = y := by
  have h := sub_pow_prime hp (CharP.cast_eq_zero F p) x y
  rw [hx, hy, sub_self] at h
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)

/-- The claim `m2`. -/
theorem certificate :
    -- in a commutative ring in which the prime number `p` is zero
    (∀ (p : ℕ), p.Prime → ∀ (R : Type*) [CommRing R], (p : R) = 0 →
      ∀ x y : R, (x - y) ^ p = x ^ p - y ^ p) ∧
    -- in a field of characteristic `p` an element `c` has at most one `p`-th root
    (∀ (p : ℕ), p.Prime → ∀ (F : Type*) [Field F] [CharP F p],
      ∀ c x y : F, x ^ p = c → y ^ p = c → x = y) ∧
    -- the binomial coefficients between the two outer ones are multiples of `p`
    (∀ p k : ℕ, p.Prime → 0 < k → k < p → p ∣ p.choose k) ∧
    -- the coefficients for `p = 5`, in every commutative ring
    (∀ (R : Type*) [CommRing R] (x y : R), (x - y) ^ 5 =
      1 * x ^ 5 + (-5) * (x ^ 4 * y) + 10 * (x ^ 3 * y ^ 2) + (-10) * (x ^ 2 * y ^ 3) +
        5 * (x * y ^ 4) + (-1) * y ^ 5) := by
  exact ⟨fun p hp R _ h => sub_pow_prime hp h, fun p hp F _ _ c x y => root_unique hp,
    fun p k hp => dvd_binomial hp, fun R _ x y => by ring⟩

end Arche.Developments.ConsistentChoices.Claim2
