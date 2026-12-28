import Arche.Lessons.Astra.ClaimsPrimesFirst1.Bill

namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Account
open Finset Real Bill

noncomputable def M (n : ℕ) := ∑ p ∈ Nat.primesLE n, log p / (p:ℝ)

/-- The first term in Legendre's sum suffices for the upper bound. -/
lemma upper (n : ℕ) (hn : 1 ≤ n) : M n ≤ log n + log 4 := by
  have low : n * M n - (∑ p ∈ Nat.primesLE n, log p) ≤ log n.factorial := by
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
  have hθ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hθ
  have hf := Nat.factorial_pos n
  have h := log_le_log (by positivity : 0 < (n.factorial:ℝ))
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  rw [log_pow] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith

/-- A telescoping majorant retaining the boundary term (compare ArithmeticFunctions.Mertens). -/
lemma tail (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Icc 2 n, log m / ((m:ℝ)*(m-1))) + log n / n + 2/n ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ, add_sub_cancel_right]
    have h : 0 < (n:ℝ) := by positivity
    have key : log (n+1:ℝ) / ((n+1:ℝ)*n) + log (n+1:ℝ)/(n+1:ℝ) - log n/n ≤
        1/(n:ℝ)^2 := by
      calc
        _ = (log (n+1:ℝ) - log n) / n := by field_simp; ring
        _ ≤ _ := by rw [sq, ← div_div]; exact div_le_div_of_nonneg_right (increment h) h.le
    by_cases e : n = 1
    · subst n
      norm_num
      linarith [log_two_lt_d9]
    · have g : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have : 1/(n:ℝ)^2 + 2/(n+1:ℝ) ≤ 2/(n:ℝ) := by
        field_simp
        nlinarith
      linarith

lemma lower (n : ℕ) (hn : 1 ≤ n) :
    log n - 1 + 1/n ≤ M n + 2 := by
  apply (paid n hn).trans
  rw [← sub_le_iff_le_add', M, ← sum_sub_distrib]
  have bound : ∑ m ∈ Icc 2 n, log m / ((m:ℝ)*(m-1)) ≤ 2 := by
    have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    linarith [tail n hn, div_nonneg hl (Nat.cast_nonneg n), show 0 ≤ 2/(n:ℝ) by positivity]
  apply le_trans _ bound
  refine le_trans (b := ∑ p ∈ Nat.primesLE n, log p / ((p:ℝ)*(p-1))) ?_ ?_
  · apply sum_le_sum
    intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    have : 0 < (p:ℝ)-1 := by linarith
    exact le_of_eq (by field_simp; ring)
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
    · intro m hm _
      have h : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from le_trans
        (by decide : 1 ≤ (2:ℕ)) (mem_Icc.mp hm).1)
      exact div_nonneg (log_nonneg h) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))

theorem certificate (x : ℝ) (hx : 1 ≤ x) :
    |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, log p / (p:ℝ)) - log x| < 3 := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : (Icc 1 n).filter Nat.Prime = Nat.primesLE n := by
    ext p
    rw [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.one_lt.le, h.1⟩, h.2⟩⟩
  rw [he]
  change |M n - log x| < 3
  have hl : log n ≤ log x := log_le_log (by positivity) (Nat.floor_le (by linarith))
  have hu : log x < log ((n:ℝ)+1) := log_lt_log (by linarith) (Nat.lt_floor_add_one x)
  have hf : log 4 = 2 * log 2 := by
    have h := log_pow (2 : ℝ) 2
    norm_num at h
    exact h
  rw [abs_lt]
  constructor <;> linarith [upper n hn, lower n hn, increment (t := n) (by positivity), log_two_lt_d9]

end Arche.Lessons.Astra.ClaimsPrimesFirst1.Account
