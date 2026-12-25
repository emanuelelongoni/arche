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

/-- Legendre's formula: for `i ≤ p ^ k` the terms with `j > k` are `0`. -/
theorem legendre {k i : ℕ} (hi : i ≤ p ^ k) :
    multiplicity p i ! = ∑ j ∈ Finset.Ico 1 (k + 1), i / p ^ j :=
  multiplicity_factorial (Nat.lt_succ_of_le ((Nat.log_mono_right hi).trans_eq
    (Nat.log_pow hp.out.one_lt k)))

omit hp in
/-- `p ^ k (1/p + ⋯ + 1/p ^ k) = p ^ (k - 1) + ⋯ + p + 1`. -/
theorem sum_powers (k : ℕ) :
    ∑ j ∈ Finset.Ico 1 (k + 1), p ^ (k - j) = ∑ j ∈ Finset.range k, p ^ j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Finset.sum_range_reflect (fun j => p ^ j)]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.sub_sub]

/-- Step 1. `m = v(n!) = p^(k-1) + ⋯ + p + 1` for `n = p ^ k`. -/
theorem m_eq (k : ℕ) : multiplicity p (p ^ k)! = ∑ j ∈ Finset.range k, p ^ j := by
  rw [legendre le_rfl, ← sum_powers]
  refine Finset.sum_congr rfl fun j hj => Nat.pow_div ?_ hp.out.pos
  have := (Finset.mem_Ico.1 hj).2; omega

/-- Step 1. `m` is not divisible by `p`, so it is prime to `n`. -/
theorem m_coprime {k : ℕ} (hk : 1 ≤ k) : Nat.gcd (multiplicity p (p ^ k)!) (p ^ k) = 1 := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd, m_eq k]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ', pow_zero]
  intro h
  have h1 : p ∣ ∑ j ∈ Finset.range k, p ^ (j + 1) :=
    Finset.dvd_sum fun j _ => dvd_pow_self p (by omega)
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h))

/-- Step 2. `v(i!) = ∑ ⌊i / p ^ j⌋ ≤ i ∑ 1 / p ^ j = m i / n` for `0 ≤ i ≤ n`, after multiplication
by `n = p ^ k`. -/
theorem step2 (k i : ℕ) (hi : i ≤ p ^ k) :
    multiplicity p i ! * p ^ k ≤ multiplicity p (p ^ k)! * i := by
  rw [legendre hi, m_eq, ← sum_powers, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj : j ≤ k := by have := (Finset.mem_Ico.1 hj).2; omega
  calc i / p ^ j * p ^ k = p ^ (k - j) * (i / p ^ j * p ^ j) := by
        rw [← Nat.sub_add_cancel hj, pow_add, Nat.add_sub_cancel]; ring
    _ ≤ p ^ (k - j) * i := Nat.mul_le_mul_left _ (Nat.div_mul_le_self i _)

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
