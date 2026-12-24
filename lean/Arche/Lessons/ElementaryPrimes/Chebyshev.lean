import Mathlib

/-! The least common multiple of the first integers: nt.elementary-primes.chebyshev.proof. -/

namespace Arche.Lessons.ElementaryPrimes.Chebyshev
open Finset Real
open scoped _root_.Chebyshev
noncomputable section

/-- The least common multiple of `1, …, n`. -/
def L (n : ℕ) : ℕ := (Icc 1 n).lcm id

lemma dvd_L {m n : ℕ} (h : 1 ≤ m) (h' : m ≤ n) : m ∣ L n :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨h, h'⟩)

lemma L_ne (n : ℕ) : L n ≠ 0 := by
  unfold L
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp

lemma L_mono {m n : ℕ} (h : m ≤ n) : L m ≤ L n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (L_ne n)) (Finset.lcm_dvd fun _ hk =>
    dvd_L (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans h))

/-- Step 1. The exponent of `p` in `L n` is the greatest `k` with `p ^ k ≤ n`. -/
lemma exponent {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) : (L n).factorization p = p.log n := by
  refine le_antisymm ?_ ?_
  · unfold L
    rw [Finset.factorization_lcm (fun k hk => by have := mem_Icc.mp hk; simp; omega)]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp hm
    refine Nat.le_log_of_pow_le hp.one_lt (le_trans ?_ h2)
    exact Nat.ordProj_le p (by simp; omega)
  · exact (hp.pow_dvd_iff_le_factorization (L_ne n)).mp
      (dvd_L (Nat.pow_pos hp.pos) (Nat.pow_log_le_self p (by omega)))

lemma support {n p : ℕ} (hn : 1 ≤ n) (hp : p ∈ (L n).primeFactors) : p ∈ Nat.primesLE n := by
  obtain ⟨pp, h, -⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primesLE.mpr ⟨?_, pp⟩
  have e := (pp.dvd_iff_one_le_factorization (L_ne n)).mp h
  rw [exponent hn pp] at e
  exact (Nat.log_pos_iff.mp e).1

lemma log_L {n : ℕ} (hn : 1 ≤ n) :
    log (L n) = ∑ p ∈ Nat.primesLE n, (p.log n : ℝ) * log p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (L_ne n)]
  rw [Finsupp.prod, Nat.support_factorization]
  push_cast
  rw [log_prod fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity]
  rw [← sum_subset (fun p hp => support hn hp) fun p hp h => ?_]
  · refine sum_congr rfl fun p hp => ?_
    rw [log_pow, exponent hn (Nat.prime_of_mem_primeFactors hp)]
  · rw [← exponent hn (Nat.mem_primesLE.mp hp).2, ← Nat.support_factorization] at *
    rw [Finsupp.notMem_support_iff.mp h]
    simp

/-- Part (a). -/
lemma part_a {n : ℕ} (hn : 1 ≤ n) : (L n : ℝ) = exp (ψ n) := by
  rw [_root_.Chebyshev.psi_eq_sum_mul_log_prime, ← log_L hn, exp_log]
  exact_mod_cast Nat.pos_of_ne_zero (L_ne n)

/-- Each prime power is at most `n`: `L n ≤ n ^ π(n)`, in logarithmic form. -/
lemma log_L_le {n : ℕ} (hn : 1 ≤ n) : log (L n) ≤ Nat.primeCounting n * log n := by
  rw [log_L hn, ← Nat.primesLE_card_eq_primeCounting, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  have := (Nat.mem_primesLE.mp hp).2.pos
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p (by omega))

/-- The integral of Step 2. -/
def I (k : ℕ) : ℝ := ∫ x in (0:ℝ)..1, x ^ k * (1 - x) ^ k

lemma I_eq (k : ℕ) :
    I k = ∑ j ∈ range (k + 1), (-1) ^ j * (k.choose j : ℝ) * (1 / ((k + j + 1 : ℕ) : ℝ)) := by
  have e : ∀ x : ℝ, x ^ k * (1 - x) ^ k =
      ∑ j ∈ range (k + 1), (-1) ^ j * (k.choose j : ℝ) * x ^ (k + j) := by
    intro x
    rw [sub_eq_neg_add, add_pow, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [neg_pow, one_pow, pow_add]
    ring
  unfold I
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    (by fun_prop : Continuous fun x : ℝ => (-1) ^ j * (k.choose j : ℝ) * x ^ (k + j)).intervalIntegrable _ _]
  refine sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp

/-- All denominators divide `L (2k+1)`. -/
lemma integer (k : ℕ) : ∃ z : ℤ, I k * L (2 * k + 1) = z := by
  have h : ∀ j ∈ range (k + 1), ∃ z : ℤ,
      (-1) ^ j * (k.choose j : ℝ) * (1 / ((k + j + 1 : ℕ) : ℝ)) * L (2 * k + 1) = z := by
    intro j hj
    obtain ⟨q, hq⟩ := dvd_L (m := k + j + 1) (n := 2 * k + 1) (by omega)
      (by have := mem_range.mp hj; omega)
    refine ⟨(-1) ^ j * k.choose j * q, ?_⟩
    have : ((k + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hq, Nat.cast_mul]
    push_cast at this ⊢
    field_simp
  choose! z hz using h
  refine ⟨∑ j ∈ range (k + 1), z j, ?_⟩
  rw [I_eq, sum_mul, sum_congr rfl hz]
  push_cast
  rfl

lemma I_pos (k : ℕ) : 0 < I k := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun x : ℝ => x ^ k * (1 - x) ^ k).intervalIntegrable _ _)
    (fun x hx => ?_) one_pos
  have := hx.1
  have : 0 < 1 - x := by linarith [hx.2]
  positivity

lemma I_le (k : ℕ) : I k ≤ (1 / 4) ^ k := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((by fun_prop : Continuous fun x : ℝ => x ^ k * (1 - x) ^ k).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun _ : ℝ => ((1:ℝ) / 4) ^ k).intervalIntegrable _ _)
    (fun x hx => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hx.1 (by linarith [hx.2]))
        (by nlinarith [sq_nonneg (x - 1 / 2)]) k)
  simpa [I] using h

/-- Step 2, for odd numbers. -/
lemma four_pow_le (k : ℕ) : 4 ^ k ≤ L (2 * k + 1) := by
  obtain ⟨z, hz⟩ := integer k
  have L0 : (0:ℝ) < L (2 * k + 1) := by exact_mod_cast Nat.pos_of_ne_zero (L_ne _)
  have z0 : (0:ℝ) < z := hz ▸ mul_pos (I_pos k) L0
  have z1 : (1:ℝ) ≤ z := by exact_mod_cast (show 0 < z by exact_mod_cast z0)
  have h : (1:ℝ) ≤ (1 / 4) ^ k * L (2 * k + 1) :=
    (hz ▸ z1).trans (mul_le_mul_of_nonneg_right (I_le k) L0.le)
  rw [one_div_pow, one_div_mul_eq_div, one_le_div (by positivity)] at h
  exact_mod_cast h

lemma odd_bound {n : ℕ} (h : Odd n) : 2 ^ (n - 1) ≤ L n := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.add_sub_cancel, pow_mul]
  exact four_pow_le k

lemma part_b {n : ℕ} (hn : 1 ≤ n) : (2:ℝ) ^ ((n:ℤ) - 2) ≤ L n := by
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := by
      obtain ⟨m, rfl⟩ := h; exact ⟨m - 1, by omega⟩
    have := (four_pow_le k).trans (L_mono (show 2 * k + 1 ≤ 2 * k + 2 by omega))
    have e : (2:ℝ) ^ (((2 * k + 2 : ℕ) : ℤ) - 2) = 4 ^ k := by
      rw [show ((2 * k + 2 : ℕ) : ℤ) - 2 = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_mul]
      norm_num
    rw [e]
    exact_mod_cast this
  · have h1 : (2:ℝ) ^ (n - 1) ≤ L n := by exact_mod_cast odd_bound h
    refine le_trans ?_ h1
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- nt.elementary-primes.chebyshev.proof, parts (a), (b) with the better bound for odd `n`,
and (c). -/
theorem chebyshev (n : ℕ) (hn : 1 ≤ n) :
    (((Icc 1 n).lcm id : ℕ) : ℝ) = exp (ψ n) ∧
    ((2:ℝ) ^ ((n:ℤ) - 2) ≤ ((Icc 1 n).lcm id : ℕ) ∧
      (Odd n → 2 ^ (n - 1) ≤ (Icc 1 n).lcm id)) ∧
    (2 ≤ n → log 2 * (((n:ℝ) - 2) / log n) ≤ Nat.primeCounting n) := by
  refine ⟨part_a hn, ⟨part_b hn, odd_bound⟩, fun h2 => ?_⟩
  have l : 0 < log (n:ℝ) := log_pos (by exact_mod_cast h2)
  have h := (log_le_log (by positivity) (part_b hn)).trans (log_L_le hn)
  rw [log_zpow] at h
  push_cast at h
  rw [← mul_div_assoc, div_le_iff₀ l]
  linarith

end
end Arche.Lessons.ElementaryPrimes.Chebyshev
