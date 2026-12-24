import Arche.Lessons.PadicAnalysis.Sums
import Arche.Lessons.Padic.Exponential

/-! Step 1 of nt.padic-analysis.logarithm.proof: the two series, their convergence, and the sizes. -/

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.LogarithmTerms
open Shared Sums

/-- `log u = ∑_{n ≥ 1} (-1)^(n-1) (u-1)^n / n`. The term for `n = 0` is zero in Lean. -/
noncomputable def plog {K : Type*} [NormedField K] (u : K) : K :=
  ∑' n : ℕ, (-1)^(n+1) / n * (u-1)^n

/-- `exp x = ∑ x^n / n!`. -/
noncomputable def pexp {K : Type*} [NormedField K] (x : K) : K := ∑' n : ℕ, x^n / n.factorial

/-- `ρ = p ^ (-1/(p-1))`. -/
noncomputable def rho (p : ℕ) : ℝ := (p:ℝ)^((-1:ℝ)/((p:ℝ)-1))

section real
variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]

lemma one_lt : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt

lemma rho_pos : 0 < rho p := Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt p)) _

lemma rho_lt_one : rho p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (one_lt p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (one_lt p)))

/-- If `|c| ≥ ρ^(n-1)`, then `|x^n / c| ≤ ρ (|x|/ρ)^n`. -/
lemma term_bound {c : K} {n : ℕ} (h : rho p ^ (n+1) ≤ rho p * ‖c‖) (x : K) :
    ‖x^(n+1) / c‖ ≤ rho p * (‖x‖ / rho p)^(n+1) := by
  have r := rho_pos p
  have pos : 0 < ‖c‖ := by
    by_contra! z
    exact ((pow_pos r (n+1)).trans_le h).not_ge (mul_nonpos_of_nonneg_of_nonpos r.le z)
  rw [norm_div, norm_pow, div_pow, div_le_iff₀ pos, mul_right_comm, mul_div_assoc', le_div_iff₀
    (pow_pos r _), mul_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma inv_bound {c : K} {k : ℕ} (h : rho p ^ (k+1) ≤ rho p * ‖c‖) : ‖c⁻¹‖ * rho p ^ (k+1) ≤ 1 := by
  by_cases z : c = 0
  · simp [z]
  rw [norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr z), mul_one]
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (rho_lt_one p).le)

lemma quot_lt {x : K} (hx : ‖x‖ < rho p) : ‖x‖ / rho p < 1 := (div_lt_one (rho_pos p)).mpr hx

end real

section size
variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

include p

lemma norm_nat (n : ℕ) : ‖(n:K)‖ = ‖(n:ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']

lemma norm_nat_le (n : ℕ) : ‖(n:K)‖ ≤ 1 := by
  rw [norm_nat p]
  simpa using Padic.norm_int_le_one (p := p) n

lemma norm_nat_eq {n : ℕ} (hn : n ≠ 0) : ‖(n:K)‖ = ((p:ℝ)^multiplicity p n)⁻¹ := by
  rw [norm_nat p, ← Rat.cast_natCast, Padic.eq_padicNorm,
    padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr hn),
    padicValRat.of_nat, zpow_neg, zpow_natCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]

/-- `|n| ≥ 1/n`. -/
lemma norm_nat_ge (n : ℕ) : ‖(n:K)⁻¹‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [norm_inv, norm_nat_eq p hn.ne', inv_inv]
  exact_mod_cast Nat.le_of_dvd hn (pow_multiplicity_dvd p n)

/-- The idea: `n!` is divisible by `p` at most `(n-1)/(p-1)` times, so `|n!| ≥ ρ^(n-1)`. -/
lemma factorial_ge (n : ℕ) : rho p ^ (n+1) ≤ rho p * ‖((n+1).factorial : K)‖ := by
  have pp := one_lt p
  have count := (Padic.Exponential.exponential (0 : ℚ_[p])).1 (n+1)
  have digit : 1 ≤ (p.digits (n+1)).sum := by
    by_contra! h
    have zero : (p.digits (n+1)).sum = 0 := by omega
    have := Nat.modEq_digits_sum
    have last := Nat.getLast_digit_ne_zero p (Nat.succ_ne_zero n)
    exact last (List.sum_eq_zero_iff.mp zero _ (List.getLast_mem _))
  have le : ((p:ℝ)-1) * multiplicity p (n+1).factorial ≤ n := by
    have : (p-1) * multiplicity p (n+1).factorial ≤ n := by omega
    have := (Nat.cast_le (α := ℝ)).mpr this
    rwa [Nat.cast_mul, Nat.cast_sub hp.out.pos, Nat.cast_one] at this
  rw [pow_succ', norm_nat_eq p (Nat.factorial_ne_zero _)]
  refine mul_le_mul_of_nonneg_left ?_ (rho_pos p).le
  rw [rho, ← Real.rpow_mul_natCast (by linarith), ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le pp.le ?_
  have pos := sub_pos.mpr pp
  rw [div_mul_eq_mul_div, div_le_iff₀ pos]
  linarith

/-- As `|n| ≥ |n!|`, the same bound holds for `n`. -/
lemma nat_ge (n : ℕ) : rho p ^ (n+1) ≤ rho p * ‖((n+1 : ℕ) : K)‖ := by
  refine (factorial_ge p (K := K) n).trans (mul_le_mul_of_nonneg_left ?_ (rho_pos p).le)
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_le p _)

end size

section series
variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]

include p

/-- Step 1. The series for the logarithm converges for `|x| < 1`. -/
lemma log_sums {u : K} (hu : ‖u-1‖ < 1) :
    Sums (fun n : ℕ => (-1)^(n+1) / n * (u-1)^n) (plog u) := by
  refine sums_tsum (squeeze_zero_norm (fun n => ?_)
    (tendsto_self_mul_const_pow_of_lt_one (norm_nonneg _) hu))
  rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_nat_ge p n) (by positivity)

/-- Step 1. The exponential series converges for `|x| < ρ`. -/
lemma exp_sums {x : K} (hx : ‖x‖ < rho p) : Sums (fun n : ℕ => x^n / n.factorial) (pexp x) := by
  refine sums_tsum ((tendsto_add_atTop_iff_nat 1).mp (squeeze_zero_norm
    (fun n => term_bound p (factorial_ge p n) x) ?_))
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by have := rho_pos p; positivity)
    (quot_lt p hx)).comp (tendsto_add_atTop_nat 1)).const_mul (rho p)
  rwa [mul_zero] at this

omit [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
/-- Step 1. In both series the first term is the largest one. -/
lemma first_largest {x l : K} (hx : ‖x‖ < rho p) {c : ℕ → K} (c0 : c 0 = 0) (c1 : c 1 = x)
    (h : ∀ n, ‖c (n+1)‖ ≤ rho p * (‖x‖ / rho p)^(n+1)) (hl : Sums c l) : ‖l‖ = ‖x‖ := by
  by_cases z : x = 0
  · have (n : ℕ) : c n = 0 := by
      rcases n with _ | n
      · exact c0
      · simpa [z] using h n
    have := hl.unique (sums_finite 0 fun n _ => this n)
    simp [this, z]
  have pos := norm_pos_iff.mpr z
  have r := rho_pos p
  rw [← c1]
  refine hl.norm_eq 1 fun n hn => ?_
  rcases n with _ | _ | n
  · rwa [c0, norm_zero, c1]
  · exact (hn rfl).elim
  · refine (h (n+1)).trans_lt ?_
    rw [c1, pow_succ, ← mul_assoc, mul_comm (rho p), mul_assoc, mul_div_cancel₀ _ r.ne']
    exact mul_lt_of_lt_one_left pos (pow_lt_one₀ (by positivity) (quot_lt p hx) (by omega))

lemma exp_size {x : K} (hx : ‖x‖ < rho p) : ‖pexp x - 1‖ = ‖x‖ := by
  have h := (exp_sums p hx).sub (sums_finite (x := fun n => if n = 0 then (1:K) else 0) 1
    fun n hn => ite_eq_right (by omega))
  simp only [sum_range_one, ite_true] at h
  refine first_largest p hx (by simp) (by simp) (fun n => ?_) h
  simpa using term_bound p (factorial_ge p n) x

lemma log_size {x : K} (hx : ‖x‖ < rho p) : ‖plog (1+x)‖ = ‖x‖ := by
  have h := log_sums p (u := 1+x) (by simpa using hx.trans (rho_lt_one p))
  simp only [add_sub_cancel_left] at h
  refine first_largest p hx (by simp) (by simp) (fun n => ?_) h
  have := term_bound p (nat_ge p n) x
  rwa [div_mul_eq_mul_div, mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

end series

end Arche.Lessons.PadicAnalysis.LogarithmTerms
