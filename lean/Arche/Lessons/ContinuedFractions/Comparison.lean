import Arche.Lessons.Approximation.ContinuedFraction

/-! Auxiliary lemmas for the family: the numbers `q_k α - p_k`, their signs and sizes, and the
first step of nt.units.half-square.proof. The index is shifted as in `ContinuedFraction.lean`:
`p x n`, `q x n` are the numerator and the denominator with the number `n - 1`. -/

namespace Arche.Lessons.ContinuedFractions.Comparison
open Arche.Lessons.Approximation.ContinuedFraction
noncomputable section

/-- The absolute value of `q_{n-1} α - p_{n-1}`, written with its sign. -/
def e (x : ℝ) (n : ℕ) : ℝ := (-1)^n * (p x n - q x n * x)

lemma e_rec (x : ℝ) (n : ℕ) : e x n = a x (n+1) * e x (n+1) + e x (n+2) := by
  simp only [e, p, q, pow_succ]
  push_cast
  ring

variable {x : ℝ} (h : Irrational x)
include h

lemma digit_pos (n : ℕ) : 1 ≤ a x (n+1) :=
  Int.le_floor.mpr (by push_cast; exact (large h n).le)

lemma e_t (n : ℕ) : e x n = t x (n+1) * e x (n+1) := by
  have v := value h n
  have Q : (0:ℝ) < q x (n+2) := by exact_mod_cast (pos h (n+1)).2
  have D := (Q.trans (den h n)).ne'
  rw [eq_div_iff D] at v
  simp only [e, pow_succ]
  linear_combination (-(-1)^n) * v

lemma e_pos (n : ℕ) : 0 < e x n := by
  induction n with
  | zero => simp [e, p, q]
  | succ n ih =>
    rw [e_t h n] at ih
    exact (pos_iff_pos_of_mul_pos ih).mp (one_pos.trans (large h n))

/-- `e` is the absolute value: the signs of neighbours are opposite. -/
lemma abs_delta (n : ℕ) : |q x n * x - p x n| = e x n := by
  rw [← abs_of_pos (e_pos h n), e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]

/-- The numbers `|q_k α - p_k|` decrease strictly. -/
lemma e_succ_lt (n : ℕ) : e x (n+1) < e x n := by
  rw [e_rec x n]
  have A : (1:ℝ) ≤ a x (n+1) := by exact_mod_cast digit_pos h n
  nlinarith [e_pos h (n+1), e_pos h (n+2)]

lemma e_anti : StrictAnti (e x) := strictAnti_nat_of_succ_lt (e_succ_lt h)

lemma q_step (n : ℕ) : q x (n+1) + q x n ≤ q x (n+2) := by
  rw [q]
  nlinarith [digit_pos h n, (pos h n).2]

lemma q_mono : Monotone (q x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => simp [q]
  | succ n => linarith [q_step h n, (pos h n).1]

lemma q_strict (n : ℕ) : q x (n+2) < q x (n+3) := by
  linarith [q_step h (n+1), (pos h n).2]

lemma le_q (n : ℕ) : (n:ℤ) ≤ q x (n+1) := by
  induction n with
  | zero => simp [q]
  | succ n ih =>
    cases n with
    | zero =>
      have : 0 < q x 2 := (pos h 1).2
      change ((0+1:ℕ):ℤ) ≤ q x 2
      omega
    | succ n =>
      have := q_strict h n
      change ((n+1:ℕ):ℤ) ≤ q x (n+2) at ih
      change ((n+1+1:ℕ):ℤ) ≤ q x (n+3)
      omega

/-- Every denominator lies between two neighbours `q_k ≤ v < q_{k+1}`. -/
lemma locate {v : ℤ} (hv : 1 ≤ v) : ∃ n, q x (n+1) ≤ v ∧ v < q x (n+2) := by
  classical
  have ex : ∃ n, v < q x (n+2) := ⟨v.toNat, by
    have : ((v.toNat+1:ℕ):ℤ) ≤ q x (v.toNat+2) := le_q h (v.toNat+1)
    omega⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  rcases hn : Nat.find ex with _ | n
  · simpa [q] using hv
  · exact not_lt.mp (Nat.find_min ex (by omega))

/-- nt.continued-fractions.closest.proof (also step 1 of nt.units.half-square.proof). If `0 < v < q_{k+1}`, then `|v α - u| ≥ |q_k α - p_k|`. -/
theorem compare (n : ℕ) (u v : ℤ) (hv : 0 < v) (hn : v < q x (n+2)) :
    |q x (n+1) * x - p x (n+1)| ≤ |v * x - u| := by
  have S : ((-1:ℤ)^n) * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  have d := det x (n+1)
  rw [pow_succ] at d
  -- the integers with p = U p_k + V p_{k+1} and q = U q_k + V q_{k+1}
  obtain ⟨U, V, hu, hw⟩ : ∃ U V : ℤ, u = U * p x (n+1) + V * p x (n+2) ∧
      v = U * q x (n+1) + V * q x (n+2) := by
    refine ⟨(-1)^n * (p x (n+2) * v - q x (n+2) * u),
      (-1)^n * (q x (n+1) * u - p x (n+1) * v), ?_, ?_⟩
    · linear_combination (-u) * S - (-1)^n * u * d
    · linear_combination (-v) * S - (-1)^n * v * d
  have Q := (pos h n).2
  have Q' := (pos h (n+1)).2
  have e1 := e_pos h (n+1)
  have e2 := e_pos h (n+2)
  have form : v * x - u = (-1)^n * (U * e x (n+1) - V * e x (n+2)) := by
    have S' : ((-1:ℝ)^n) * (-1)^n = 1 := by exact_mod_cast S
    rw [hu, hw]
    simp only [e, pow_succ]
    push_cast
    linear_combination (-(U * q x (n+1) * x + V * q x (n+2) * x - U * p x (n+1) - V * p x (n+2))) * S'
  rw [abs_delta h, form, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rcases lt_trichotomy V 0 with hV | hV | hV
  · have hU : 1 ≤ U := by
      by_contra c
      nlinarith
    have hU' : (1:ℝ) ≤ U := by exact_mod_cast hU
    have hV' : (V:ℝ) < 0 := by exact_mod_cast hV
    exact le_trans (by nlinarith) (le_abs_self _)
  · subst hV
    have hU : 1 ≤ U := by
      by_contra c
      nlinarith
    have hU' : (1:ℝ) ≤ U := by exact_mod_cast hU
    exact le_trans (by push_cast; nlinarith) (le_abs_self _)
  · have hU : U ≤ -1 := by
      by_contra c
      nlinarith
    have hU' : (U:ℝ) ≤ -1 := by exact_mod_cast hU
    have hV' : (0:ℝ) < V := by exact_mod_cast hV
    exact le_trans (by nlinarith) (neg_le_abs _)

end
end Arche.Lessons.ContinuedFractions.Comparison
