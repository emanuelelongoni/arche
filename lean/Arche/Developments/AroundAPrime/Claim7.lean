import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AroundAPrime.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.points.near.around-a-prime`, the problem "A fraction near every prime".
The proofs follow the page: the integers `n` such that `nx` is an integer form an ideal, and an equation for `a/(pᵏb)`
is multiplied by `(pᵏb)ⁿ`.
-/

/-- The number `x` can be written with a denominator that is not divisible by `p`. -/
def Near (p : ℕ) (x : ℚ) : Prop := ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ x = a / b

/-- The integers `n` such that `nx` is an integer. -/
def denominators (x : ℚ) : Ideal ℤ where
  carrier := {n | ∃ m : ℤ, n * x = m}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro n n' ⟨m, h⟩ ⟨m', h'⟩
    exact ⟨m + m', by push_cast; rw [add_mul, h, h']⟩
  smul_mem' := by
    rintro c n ⟨m, h⟩
    exact ⟨c * m, by rw [smul_eq_mul]; push_cast; rw [mul_assoc, h]⟩

/-- Part (a): the ideal lies in no `(p)`, so it contains `1`. -/
theorem integer (x : ℚ) (h : ∀ p : ℕ, p.Prime → Near p x) : ∃ n : ℤ, x = n := by
  have outside : ∀ p : ℕ, p.Prime → ¬ denominators x ≤ Ideal.span {(p : ℤ)} := by
    intro p hp le
    obtain ⟨a, b, hb, hx⟩ := h p hp
    have b0 : (b : ℚ) ≠ 0 := by
      intro h0
      exact hb (by rw [Int.cast_eq_zero.1 h0]; exact dvd_zero _)
    exact hb (Ideal.mem_span_singleton.1 (le ⟨a, by rw [hx, mul_div_cancel₀ _ b0]⟩))
  obtain ⟨g, hg⟩ : ∃ g, denominators x = Ideal.span {g} := (IsPrincipalIdealRing.principal _).principal
  have g1 : g.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd hne
    refine outside p hp ?_
    rw [hg, Ideal.span_singleton_le_span_singleton]
    exact Int.natCast_dvd.2 d
  have one : (1 : ℤ) ∈ denominators x := by
    rw [hg, Ideal.mem_span_singleton]
    exact (Int.isUnit_iff_natAbs_eq.2 g1).dvd
  obtain ⟨m, hm⟩ := one
  exact ⟨m, by rw [← hm, Int.cast_one, one_mul]⟩

/-- Part (b): a number that satisfies such an equation has, near each prime `p`, a denominator without the factor
`p`. -/
theorem near_of_equation (x : ℚ) (n : ℕ) (c : ℕ → ℤ)
    (h : x ^ n + ∑ i ∈ Finset.range n, (c i : ℚ) * x ^ i = 0) (p : ℕ) (hp : p.Prime) : Near p x := by
  refine ⟨x.num, x.den, fun hd => ?_, by rw [Int.cast_natCast, Rat.num_div_den]⟩
  have hp' := Nat.prime_iff_prime_int.1 hp
  have d0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.den_nz
  have hx : x * x.den = x.num := Rat.mul_den_eq_num x
  -- the equation times the `n`-th power of the denominator
  have e : x.num ^ n + ∑ i ∈ Finset.range n, c i * x.num ^ i * (x.den : ℤ) ^ (n - i) = 0 := by
    have : (x ^ n + ∑ i ∈ Finset.range n, (c i : ℚ) * x ^ i) * (x.den : ℚ) ^ n = 0 := by rw [h, zero_mul]
    rw [add_mul, ← mul_pow, hx, Finset.sum_mul] at this
    have s : ∀ i ∈ Finset.range n, (c i : ℚ) * x ^ i * (x.den : ℚ) ^ n =
        c i * x.num ^ i * (x.den : ℚ) ^ (n - i) := by
      intro i hi
      rw [← hx, mul_pow, ← Nat.add_sub_cancel' (Finset.mem_range.1 hi).le, pow_add,
        Nat.add_sub_cancel_left]
      ring
    rw [Finset.sum_congr rfl s] at this
    exact_mod_cast this
  have hsum : (p : ℤ) ∣ ∑ i ∈ Finset.range n, c i * x.num ^ i * (x.den : ℤ) ^ (n - i) :=
    Finset.dvd_sum fun i hi =>
      (hd.trans (dvd_pow_self _ (Nat.sub_pos_of_lt (Finset.mem_range.1 hi)).ne')).mul_left _
  have hnum : (p : ℤ) ∣ x.num :=
    hp'.dvd_of_dvd_pow ((dvd_add_left hsum).1 (e ▸ dvd_zero (p : ℤ)))
  have := Nat.dvd_gcd (Int.natCast_dvd.1 hnum) (Int.natCast_dvd_natCast.1 hd)
  rw [x.reduced] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-- The claim `m7`. -/
theorem certificate :
    (∀ x : ℚ, (∀ p : ℕ, p.Prime → ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ x = a / b) → ∃ m : ℤ, x = m) ∧
    (∀ (x : ℚ) (n : ℕ) (c : ℕ → ℤ), 1 ≤ n → x ^ n + ∑ i ∈ Finset.range n, (c i : ℚ) * x ^ i = 0 →
      (∀ p : ℕ, p.Prime → ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ x = a / b) ∧ ∃ m : ℤ, x = m) ∧
    ¬ ∃ x : ℚ, x ^ 2 = 2 := by
  have second : ∀ (x : ℚ) (n : ℕ) (c : ℕ → ℤ), 1 ≤ n → x ^ n + ∑ i ∈ Finset.range n, (c i : ℚ) * x ^ i = 0 →
      (∀ p : ℕ, p.Prime → ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ x = a / b) ∧ ∃ m : ℤ, x = m := fun x n c _ h =>
    ⟨near_of_equation x n c h, integer x (near_of_equation x n c h)⟩
  refine ⟨integer, second, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨-, m, rfl⟩ := second x 2 (fun i => if i = 0 then -2 else 0) (by norm_num) (by
    simp [hx])
  have hm : m ^ 2 = 2 := by exact_mod_cast hx
  have h1 : m < 2 := by nlinarith
  have h2 : -2 < m := by nlinarith
  interval_cases m <;> norm_num at hm

end Arche.Developments.AroundAPrime.Claim7
