import Mathlib
open Filter Topology Finset
namespace Arche.Lessons.Padic.Harmonic

variable {p : ℕ} [hp : Fact p.Prime]

private lemma reciprocal (m : ℕ) (hm : m ≠ 0) :
    padicNorm p (m : ℚ)⁻¹ = (p : ℚ) ^ multiplicity p m := by
  rw [padicNorm.eq_zpow_of_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hm)),
    padicValRat.inv, padicValRat.of_nat, neg_neg, zpow_natCast]

private lemma dominant {n d : ℕ} (hd : 0 < d) (h : d ≤ n) (hn : n < 2*d)
    (size : padicNorm p (d : ℚ)⁻¹ = d)
    (small : ∀ m : ℕ, 0 < m → ¬ d ∣ m → padicNorm p (m : ℚ)⁻¹ < d) :
    padicNorm p (harmonic n) = d := by
  have mem : d-1 ∈ range n := mem_range.mpr (by omega)
  let F := fun i : ℕ => ((i+1 : ℕ) : ℚ)⁻¹
  have main : padicNorm p (F (d-1)) = d := by unfold F; rw [Nat.sub_add_cancel hd, size]
  have rest : padicNorm p (∑ i ∈ (range n).erase (d-1), F i) < d := by
    apply padicNorm.sum_lt' _ (by positivity)
    intro i hi
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    rw [mem_range] at hi
    apply small (i+1) (by omega)
    rintro ⟨j,hj⟩
    have : 2 ≤ j := by
      by_contra! hlt
      interval_cases j <;> simp_all
      omega
    have := Nat.mul_le_mul_right d this
    rw [mul_comm j] at this
    omega
  change padicNorm p (∑ i ∈ range n, F i) = _
  rw [← add_sum_erase _ _ mem, padicNorm.add_eq_max_of_ne (by rw [main]; exact rest.ne'),
    main, max_eq_left rest.le]

/-- nt.padic.harmonic.proof-by-powers-of-two -/
theorem binary {n : ℕ} (hn : 2 ≤ n) : ¬ (harmonic n).isInt := by
  let k := Nat.log 2 n
  have hk : 0 < k := Nat.log_pos one_lt_two hn
  have big : 1 < 2^k := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'
  have top : n < 2 * 2^k := by
    rw [mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have norm : padicNorm 2 (harmonic n) = ↑(2^k : ℕ) := by
    apply dominant (d := 2^k) (by positivity) (Nat.pow_log_le_self _ (by omega)) top
    · rw [reciprocal _ (by positivity), ← Nat.factorization_def _ Nat.prime_two, Nat.factorization_pow]
      norm_num [Nat.Prime.factorization Nat.prime_two]
    intro m hm hdiv
    rw [reciprocal _ hm.ne', Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num)
      (lt_of_not_ge (mt (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hm.ne').mpr hdiv))
  apply padicNorm.not_int_of_not_padic_int 2
  rw [norm]
  exact_mod_cast big

private lemma primeSize {n : ℕ} (h : p ≤ n) (hn : n < 2*p) :
    padicNorm p (harmonic n) = p := by
  apply dominant hp.out.pos h hn
  · rw [reciprocal _ hp.out.ne_zero, Nat.Prime.multiplicity_self, pow_one]
  intro m hm hdiv
  rw [← one_div, padicNorm.div, padicNorm.one, (padicNorm.nat_eq_one_iff m).mpr hdiv, div_one]
  exact_mod_cast hp.out.one_lt

/-- nt.padic.harmonic.proof-by-a-large-prime -/
theorem largePrime {n : ℕ} (hn : 2 ≤ n) : ¬ (harmonic n).isInt := by
  obtain ⟨q,hq,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  let : Fact q.Prime := ⟨hq⟩
  have size := primeSize (p := q) (n := n) (by omega) (by omega)
  apply padicNorm.not_int_of_not_padic_int q
  rw [size]
  exact_mod_cast hq.one_lt


end Arche.Lessons.Padic.Harmonic
