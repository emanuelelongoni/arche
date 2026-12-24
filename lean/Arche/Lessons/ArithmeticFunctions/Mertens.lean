import Mathlib

namespace Arche.Lessons.ArithmeticFunctions.Mertens
open Finset Real

private noncomputable def M (n : ℕ) := ∑ p ∈ Nat.primesLE n, log (p:ℝ) / p

private lemma expansion (n : ℕ) :
    log n.factorial = ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * log p := by
  have he : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    by_cases h : p.Prime
    · simp [h, h.dvd_factorial, Nat.factorial_ne_zero]
    · simp [h]
  have h := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
  rw [he] at h
  conv_lhs => rw [h, Nat.cast_prod]
  rw [log_prod]
  · simp only [Nat.cast_pow, log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primesLE hp).pos
    positivity

private lemma increment {t : ℝ} (ht : 0 < t) :
    log (t+1) - log t ≤ 1/t := by
  rw [← log_div (by positivity) ht.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

-- Step 1. Induct for the lower bound and bound each factor for the upper.
private lemma size (n : ℕ) (hn : 1 ≤ n) :
    n * log n - n ≤ log n.factorial ∧ log n.factorial ≤ n * log n := by
  constructor
  · induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn' : 0 < (n:ℝ) := by positivity
      have h := (le_div_iff₀ hn').mp (increment hn')
      have hf := Nat.factorial_pos n
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
      push_cast
      linarith
  · have hf := Nat.factorial_pos n
    have h := log_le_log (by positivity : 0 < (n.factorial:ℝ))
      (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
    rwa [log_pow] at h

-- Step 2. Retain the first term of Legendre's sum.
private lemma upper (n : ℕ) (hn : 1 ≤ n) : M n ≤ log n + log 4 := by
  have h₁ : n * M n - (∑ p ∈ Nat.primesLE n, log p) ≤ log n.factorial := by
    rw [expansion, M, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have h := Nat.prime_of_mem_primesLE hp
    have hv : n/p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial h (show Nat.log p n < Nat.log p n + 2 by omega)]
      simpa using single_le_sum (f := fun i => n / p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
    have hd := Nat.lt_floor_add_one ((n:ℝ)/p)
    rw [Nat.floor_div_natCast, Nat.floor_natCast] at hd
    have hv' : (↑(n/p):ℝ) ≤ n.factorial.factorization p := by exact_mod_cast hv
    have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast h.one_lt.le)
    convert mul_le_mul_of_nonneg_right
      (show (n:ℝ)/p - 1 ≤ n.factorial.factorization p by linarith) hl using 1
    ring
  have h₂ : (∑ p ∈ Nat.primesLE n, log p) ≤ n * log 4 := by
    have h := log_le_log (Nat.cast_pos.mpr (primorial_pos n) : (0:ℝ) < primorial n)
      (show (primorial n:ℝ) ≤ 4^n by exact_mod_cast primorial_le_four_pow n)
    change log ((↑(∏ p ∈ Nat.primesLE n, p)):ℝ) ≤ _ at h
    rw [Nat.cast_prod, log_prod, log_pow] at h
    · exact h
    · exact fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos).ne'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith [(size n hn).2]

-- The reciprocal squares telescope after the first term.
private lemma squares (n : ℕ) :
    (∑ m ∈ Icc 1 n, 1 / (m:ℝ)^2) ≤ 2 := by
  by_cases hn : 1 ≤ n
  · suffices (∑ m ∈ Icc 1 n, 1 / (m:ℝ)^2) + 1/(n:ℝ) ≤ 2 by
      linarith [show (0:ℝ) ≤ 1/n by positivity]
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
      have h : 1 / ((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/(n+1:ℝ) := by
        have hpos : (0:ℝ) < n := by positivity
        field_simp
        nlinarith
      linarith
  · simp [show n = 0 by omega]

private noncomputable def errorTerm (m : ℕ) := log m / ((m:ℝ)*(m-1))

-- Step 3. Summation by parts, retaining the final boundary term.
private lemma errorBound (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Icc 2 n, errorTerm m) ≤ 2 := by
  have parts : (∑ m ∈ Icc 2 n, errorTerm m) + log n / n =
      ∑ m ∈ Icc 1 (n-1), (log ((m:ℝ)+1) - log m) / m := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
      have hs := sum_Icc_succ_top (a := 1) (b := n-1) (by omega)
        (fun m => (log ((m:ℝ)+1) - log m) / m)
      rw [Nat.sub_add_cancel hn] at hs
      rw [hs, ← ih, errorTerm, Nat.cast_succ, add_sub_cancel_right]
      have hn' : (0:ℝ) < n := by positivity
      field_simp
      ring
  have h : (∑ m ∈ Icc 1 (n-1), (log ((m:ℝ)+1) - log m) / m) ≤ 2 := by
    apply le_trans _ (squares (n-1))
    apply sum_le_sum
    intro m hm
    have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp hm).1
    rw [sq, ← div_div]
    exact div_le_div_of_nonneg_right (increment hm') hm'.le
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  linarith [div_nonneg hl (Nat.cast_nonneg n)]

-- Step 4. Use the other Legendre bound and enlarge the error sum.
private lemma lower (n : ℕ) (hn : 1 ≤ n) : log n - 3 ≤ M n := by
  have h₁ : log n.factorial ≤ n * M n + n * (∑ p ∈ Nat.primesLE n, errorTerm p) := by
    rw [expansion, M, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have h := Nat.prime_of_mem_primesLE hp
    have hp' : (1:ℝ) < p := by exact_mod_cast h.one_lt
    have hv : (n.factorial.factorization p : ℝ) ≤ (n:ℝ)/(p-1) := by
      have hd : (n.factorial.factorization p : ℝ) ≤ ↑(n/(p-1)) := by
        exact_mod_cast Nat.factorization_factorial_le_div_pred h n
      have ht := hd.trans Nat.cast_div_le
      rwa [Nat.cast_sub h.one_lt.le, Nat.cast_one] at ht
    apply (mul_le_mul_of_nonneg_right hv (log_nonneg hp'.le)).trans
    unfold errorTerm
    have hpos : (0:ℝ) < p-1 := by linarith
    apply le_of_eq
    field_simp
    ring
  have h₂ : (∑ p ∈ Nat.primesLE n, errorTerm p) ≤ 2 := by
    apply le_trans _ (errorBound n hn)
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => mem_Icc.mpr
        ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
    · intro m hm _
      have h : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from le_trans
        (by decide : 1 ≤ (2:ℕ)) (mem_Icc.mp hm).1)
      exact div_nonneg (log_nonneg h) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith [(size n hn).1, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- nt.functions.mertens-first.proof. Transfer both estimates to real x by flooring. -/
theorem mertensFirst (x : ℝ) (hx : 1 ≤ x) :
    |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, log (p:ℝ) / p) - log x| ≤ 4 := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : (Icc 1 n).filter Nat.Prime = Nat.primesLE n := by
    ext p
    rw [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.one_lt.le, h.1⟩, h.2⟩⟩
  rw [he]
  change |M n - log x| ≤ 4
  have hl : log n ≤ log x := log_le_log (by positivity) (Nat.floor_le (by linarith))
  have hu : log x ≤ log 2 + log n := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one x])
  have hf : log 4 = 2 * log 2 := by
    have h := log_pow (2 : ℝ) 2
    norm_num at h
    exact h
  rw [abs_le]
  constructor <;> linarith [upper n hn, lower n hn, log_two_lt_d9]

end Arche.Lessons.ArithmeticFunctions.Mertens
