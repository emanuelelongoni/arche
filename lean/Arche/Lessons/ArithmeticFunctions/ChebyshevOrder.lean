import Mathlib

namespace Arche.Lessons.ArithmeticFunctions.ChebyshevOrder
open Finset Real

private lemma logFour : log 4 = 2 * log 2 := by
  have h := log_pow (2 : ℝ) 2; norm_num at h; exact h

-- Step 1. Count the prime powers in the central coefficient.
private lemma evenBound (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℝ) * log 2 ≤ ((Nat.primeCounting (2*n) : ℝ) + 1) * log (2*n) := by
  have hd : n.centralBinom ∣ (2*n).factorial := by
    refine ⟨n.factorial * (2*n-n).factorial, ?_⟩
    rw [← mul_assoc]
    exact (Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)).symm
  have hs : n.centralBinom.primeFactors ⊆ Nat.primesLE (2*n) := by
    intro p hp
    obtain ⟨h, d, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.dvd_factorial.mp (d.trans hd), h⟩
  have ht : 0 < 2*n := by omega
  have hb : n.centralBinom ≤ (2*n) ^ (Nat.primeCounting (2*n)) := by
    calc
      _ = ∏ p ∈ n.centralBinom.primeFactors, p ^ n.centralBinom.factorization p :=
        Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_pos n).ne'
      _ ≤ ∏ _p ∈ n.centralBinom.primeFactors, 2*n :=
        prod_le_prod fun _ _ => Nat.pow_factorization_choose_le ht
      _ ≤ _ := by
        rw [prod_const, ← Nat.primesLE_card_eq_primeCounting]
        exact Nat.pow_le_pow_right ht (card_le_card hs)
  have h : 4^n ≤ (2*n) ^ (Nat.primeCounting (2*n) + 1) := by
    rw [pow_succ']
    exact (Nat.four_pow_le_two_mul_self_mul_centralBinom n hn).trans (Nat.mul_le_mul_left _ hb)
  have hl := log_le_log (by positivity : (0:ℝ) < 4^n)
    (show (4:ℝ)^n ≤ ((2:ℝ)*n) ^ (Nat.primeCounting (2*n) + 1) by exact_mod_cast h)
  rw [log_pow, log_pow, logFour] at hl
  push_cast at hl
  linarith

-- Step 2. Compare x with twice the floor of x/2.
private lemma lower (x : ℝ) (hx : 2 ≤ x) :
    1/6 * (x / log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  let n := ⌊x/2⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 2 * (n:ℝ) ≤ x := by linarith [Nat.floor_le (show 0 ≤ x/2 by linarith)]
  have h₃ : x/2 ≤ 2 * (n:ℝ) := by
    by_cases h : x < 4
    · linarith
    · linarith [Nat.lt_floor_add_one (x/2)]
  have hm := Nat.monotone_primeCounting (show 2*n ≤ ⌊x⌋₊ from
    Nat.le_floor (by push_cast; exact h₂))
  have hm' : (Nat.primeCounting (2*n):ℝ) ≤ Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast hm
  have hp : 1 ≤ Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨Nat.le_floor (by simpa), Nat.prime_two⟩⟩
  have hp' : (1:ℝ) ≤ Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast hp
  have hl := log_pos (show 1 < x by linarith)
  have hchain : x/2 * log 2 ≤ (↑(Nat.primeCounting ⌊x⌋₊) + 1 : ℝ) * log x := by
    apply le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
    apply (evenBound n hn).trans
    exact mul_le_mul (by linarith) (log_le_log (by positivity) h₂)
      (log_nonneg (by linarith)) (by positivity)
  have hhalf := mul_le_mul_of_nonneg_right hp' hl.le
  rw [← mul_div_assoc, div_le_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_left (show (2:ℝ)/3 ≤ log 2 by linarith [log_two_gt_d9])
    (show 0 ≤ x by linarith)]

-- Step 3. Compare the product of the large primes with the primorial.
private lemma large (x : ℝ) (hx : 2 ≤ x) :
    (↑((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ => √x < (p:ℝ)).card : ℝ) ≤
      4 * log 2 * (x / log x) := by
  let s := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ => √x < (p:ℝ)
  have hx0 : 0 < x := by linarith
  have hu : ∏ p ∈ s, p ≤ 4 ^ ⌊x⌋₊ := by
    apply le_trans _ (primorial_le_four_pow _)
    change ∏ p ∈ s, p ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, p
    exact prod_le_prod_of_subset_of_one_le (filter_subset _ _)
      fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_lt.le
  have hd : (√x)^s.card ≤ (4:ℝ)^⌊x⌋₊ := by
    calc
      _ = ∏ _p ∈ s, √x := (prod_const _).symm
      _ ≤ ∏ p ∈ s, (p:ℝ) := by
        gcongr with p hp
        exact (mem_filter.mp hp).2.le
      _ ≤ _ := by rw [← Nat.cast_prod]; exact_mod_cast hu
  have h := log_le_log (by positivity) hd
  rw [log_pow, log_pow, log_sqrt hx0.le, logFour] at h
  rw [← mul_div_assoc, le_div_iff₀ (log_pos (by linarith : 1 < x))]
  linarith [mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le) (log_pos (by norm_num : (1:ℝ)<2)).le]

/-- nt.functions.chebyshev-order.proof. Split the primes at the square root. -/
theorem chebyshevOrder (x : ℝ) (hx : 2 ≤ x) :
    1/6 * (x / log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 5 * (x / log x) := by
  refine ⟨lower x hx, ?_⟩
  let P := Nat.primesLE ⌊x⌋₊
  let S := P.filter fun p : ℕ => ¬ √x < (p:ℝ)
  have hs : S ⊆ Icc 1 ⌊√x⌋₊ := by
    intro p hp
    obtain ⟨hm, h⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hm).one_lt.le, Nat.le_floor (le_of_not_gt h)⟩
  have hc : S.card ≤ ⌊√x⌋₊ := by simpa [Nat.card_Icc] using card_le_card hs
  have hc' : (S.card:ℝ) ≤ √x :=
    le_trans (by exact_mod_cast hc) (Nat.floor_le (sqrt_nonneg x))
  have hx0 : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have ht := add_one_le_exp (log √x)
  rw [exp_log (by positivity), log_sqrt hx0.le] at ht
  have hb : √x < 2 * (x / log x) := by
    rw [← mul_div_assoc, lt_div_iff₀ hl]
    nlinarith [sq_sqrt hx0.le, mul_lt_mul_of_pos_left
      (show log x < 2 * √x by linarith) (sqrt_pos_of_pos hx0)]
  have he := card_filter_add_card_filter_not (s := P) (fun p => √x < (p:ℝ))
  rw [← Nat.primesLE_card_eq_primeCounting, ← he, Nat.cast_add]
  linarith [large x hx, mul_le_mul_of_nonneg_right
    (show 4 * log 2 ≤ 3 by linarith [log_two_lt_d9]) (div_pos hx0 hl).le]

end Arche.Lessons.ArithmeticFunctions.ChebyshevOrder
