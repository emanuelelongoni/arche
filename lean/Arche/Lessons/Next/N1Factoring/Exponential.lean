import Arche.Lessons.Next.N1Factoring.OneEdge
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic

/-!
# Pieces of the exponential series
-/

namespace Arche.Lessons.Next.N1Factoring.Exponential

open Polynomial Weights Nat

/-- The polynomial `E_n = 1 + X + X²/2! + ⋯ + Xⁿ/n!`. -/
noncomputable def E (n : ℕ) : ℚ[X] := ∑ i ∈ Finset.range (n + 1), C (1 / (i ! : ℚ)) * X ^ i

theorem coeff_E (n i : ℕ) : (E n).coeff i = if i ≤ n then 1 / (i ! : ℚ) else 0 := by
  simp [E, coeff_C_mul, coeff_X_pow]

theorem fact_ne (i : ℕ) : (1 / (i ! : ℚ)) ≠ 0 :=
  one_div_ne_zero (by exact_mod_cast i.factorial_ne_zero)

theorem natDegree_E (n : ℕ) : (E n).natDegree = n := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      rw [coeff_E, ite_eq_right (by omega)]
  · exact le_natDegree_of_ne_zero (by rw [coeff_E, ite_eq_left le_rfl]; exact fact_ne n)

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- `v(1 / i!) = -v(i!)`. -/
theorem ord_coeff (i : ℕ) : (padic p).ord (1 / (i ! : ℚ)) = -(multiplicity p i ! : ℤ) := by
  rw [padic_ord p (fact_ne i), one_div, padicValRat.inv, padicValRat.of_nat]

/-- The digits of `p ^ k` have the sum `1`. -/
theorem digits_pow (k : ℕ) : (p.digits (p ^ k)).sum = 1 := by
  have h := Nat.digits_base_pow_mul (k := k) hp.out.one_lt one_pos
  rw [mul_one] at h
  rw [h, Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt]
  simp

omit hp in
/-- The digit sum of `i ≥ 1` is at least `1`. -/
theorem one_le_digits {i : ℕ} (hi : 1 ≤ i) : 1 ≤ (p.digits i).sum := by
  have h0 : i ≠ 0 := by omega
  have h1 := Nat.getLast_digit_ne_zero p h0
  have h2 := List.single_le_sum (l := p.digits i) (fun _ _ => Nat.zero_le _) _
    (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.2 h0))
  omega

/-- Step 1. `m = v(n!) = 1 + p + ⋯ + p^(k-1)` for `n = p ^ k`. -/
theorem m_eq (k : ℕ) : (p - 1) * multiplicity p (p ^ k)! = p ^ k - 1 ∧
    multiplicity p (p ^ k)! = ∑ j ∈ Finset.range k, p ^ j := by
  have h1 : (p - 1) * multiplicity p (p ^ k)! = p ^ k - 1 := by
    rw [hp.out.sub_one_mul_multiplicity_factorial, digits_pow]
  refine ⟨h1, ?_⟩
  have h2 : 0 < p - 1 := by have := hp.out.two_le; omega
  rw [Nat.geomSum_eq hp.out.two_le, ← h1, Nat.mul_div_cancel_left _ h2]

/-- Step 1. `m` is not divisible by `p`, so it is prime to `n`. -/
theorem m_coprime {k : ℕ} (hk : 1 ≤ k) : Nat.gcd (multiplicity p (p ^ k)!) (p ^ k) = 1 := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd, (m_eq k).2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ', pow_zero]
  intro h
  have h1 : p ∣ ∑ j ∈ Finset.range k, p ^ (j + 1) :=
    Finset.dvd_sum fun j _ => dvd_pow_self p (by omega)
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h))

/-- Step 2. `v(i!) ≤ m i / n` for `0 ≤ i ≤ n`, after multiplication by `n`. -/
theorem step2 (k i : ℕ) (hi : i ≤ p ^ k) :
    multiplicity p i ! * p ^ k ≤ multiplicity p (p ^ k)! * i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have h : multiplicity p 0 ! = 0 := multiplicity_eq_zero_of_not_dvd fun h =>
      hp.out.one_lt.ne' (Nat.dvd_one.1 h)
    rw [h]; simp
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hs := one_le_digits (p := p) hi0
  refine Nat.le_of_mul_le_mul_left ?_ hp1
  rw [← mul_assoc, ← mul_assoc, hp.out.sub_one_mul_multiplicity_factorial, (m_eq k).1]
  -- the left side is `(i - s(i)) n`, the right side `(n - 1) i = i n - i`
  have h1 : (i - (p.digits i).sum) * p ^ k ≤ (i - 1) * p ^ k :=
    Nat.mul_le_mul_right _ (by omega)
  refine h1.trans ?_
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul, mul_comm i]
  omega

/-- Part (b). -/
theorem prime_power {k : ℕ} (hk : 1 ≤ k) : Irreducible (E (p ^ k)) := by
  have hn : 1 ≤ p ^ k := Nat.pow_pos hp.out.pos
  have hN : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hn
  have c0 : (E (p ^ k)).coeff 0 = 1 := by rw [coeff_E]; simp
  have cn : (E (p ^ k)).coeff (p ^ k) = 1 / ((p ^ k)! : ℚ) := by
    rw [coeff_E, ite_eq_left le_rfl]
  refine OneEdge.one_edge.{0, 0, 0}.1 ℚ (padic p) (E (p ^ k)) (p ^ k) (multiplicity p (p ^ k)! : ℤ)
    (natDegree_E _) hn (by rw [c0]; exact one_ne_zero) ?_ ?_ fun i hi _ => ?_
  · rw [c0, cn, Val.ord_one, ord_coeff]; ring
  · exact m_coprime hk
  · rw [cn, coeff_E, ite_eq_left hi, ord_coeff, ord_coeff]
    have h : (multiplicity p i ! : ℝ) * (p ^ k : ℕ) ≤ multiplicity p (p ^ k)! * i := by
      exact_mod_cast step2 k i hi
    rw [← le_div_iff₀ hN] at h
    have h2 : ((multiplicity p (p ^ k)! : ℤ) : ℝ) * (((p ^ k : ℕ) : ℝ) - i) / (p ^ k : ℕ) =
        multiplicity p (p ^ k)! - multiplicity p (p ^ k)! * i / (p ^ k : ℕ) := by
      rw [mul_sub, sub_div, mul_div_assoc, div_self hN.ne', mul_one]; simp
    rw [h2]
    simp only [Int.cast_neg, Int.cast_natCast] at *
    linarith

end

/-- x.ring.factoring.exponential.solution: (a) `E_p` is irreducible for every prime `p`, and (b)
`E_n` is irreducible for every prime power `n = p ^ k` with `k ≥ 1`. -/
theorem exponential :
    (∀ p : ℕ, p.Prime → Irreducible (E p)) ∧
    ∀ p k : ℕ, p.Prime → 1 ≤ k → Irreducible (E (p ^ k)) := by
  have hb : ∀ p k : ℕ, p.Prime → 1 ≤ k → Irreducible (E (p ^ k)) := fun p k hp hk => by
    have : Fact p.Prime := ⟨hp⟩
    exact prime_power hk
  exact ⟨fun p hp => by simpa using hb p 1 hp le_rfl, hb⟩

end Arche.Lessons.Next.N1Factoring.Exponential
