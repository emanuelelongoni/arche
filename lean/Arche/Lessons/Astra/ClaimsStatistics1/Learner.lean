import Mathlib

/-! Winning shares for the adaptive learner, the Pólya urn and the uniform mixture.
A row of length n is the prefix [0,n) of an arbitrary sequence of Booleans.
The next share uses only the count in the preceding prefix. -/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Nat
namespace Arche.Lessons.Astra.ClaimsStatistics1.Learner

def heads (x : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ range n, if x i then 1 else 0

lemma succ (x : ℕ → Bool) (n : ℕ) :
    heads x (n+1) = heads x n + if x n then 1 else 0 := sum_range_succ _ _

lemma le (x : ℕ → Bool) (n : ℕ) : heads x n ≤ n := by
  induction n with
  | zero => simp [heads]
  | succ n ih => rw [succ]; split <;> omega

/-- The probability of the next observed colour, starting with one ball of each
colour and replacing the ball with an extra copy after every draw. -/
def share (x : ℕ → Bool) (m : ℕ) : ℝ :=
  if x m then (heads x m + 1 : ℝ) / (m + 2 : ℝ)
  else ((m - heads x m : ℕ) + 1 : ℝ) / (m + 2 : ℝ)

def chance (x : ℕ → Bool) (n : ℕ) := ∏ m ∈ range n, share x m

def fortune (x : ℕ → Bool) (n : ℕ) := ∏ m ∈ range n, 2 * share x m

def fixed (x : ℕ → Bool) (n : ℕ) (c : ℝ) := ∏ m ∈ range n, if x m then c else 1-c

lemma fixed_eq (x : ℕ → Bool) (n : ℕ) (c : ℝ) :
    fixed x n c = c ^ heads x n * (1-c) ^ (n-heads x n) := by
  induction n with
  | zero => simp [fixed, heads]
  | succ n ih =>
    rw [fixed, prod_range_succ, ← fixed, ih, succ]
    have hn := le x n
    cases h : x n
    · simp only [Bool.false_eq_true, ite_false, add_zero,
        show n+1-heads x n = n-heads x n + 1 by omega, pow_succ]
      ring
    · simp [pow_succ]
      ring

lemma factorial (x : ℕ → Bool) (n : ℕ) :
    chance x n = ((heads x n)! : ℝ) * ((n-heads x n)! : ℝ) / ((n+1)! : ℝ) := by
  induction n with
  | zero => simp [heads, chance]
  | succ n ih =>
    rw [chance, prod_range_succ, ← chance, ih, succ, share, Nat.factorial_succ (n+1)]
    have hn := le x n
    cases h : x n
    · simp only [Bool.false_eq_true, ite_false, add_zero,
        show n+1-heads x n = n-heads x n + 1 by omega, Nat.factorial_succ (n-heads x n)]
      push_cast
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      ring
    · simp only [ite_true, Nat.add_sub_add_right, Nat.factorial_succ (heads x n)]
      push_cast
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      ring

lemma row (x : ℕ → Bool) (n : ℕ) :
    chance x n = 1 / (((n:ℝ)+1) * n.choose (heads x n)) := by
  have hc : (n.choose (heads x n) : ℝ) * (heads x n)! * (n-heads x n)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (le x n)
  have hn := Nat.factorial_pos n
  have hp := Nat.choose_pos (le x n)
  rw [factorial, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith

lemma beta (k l : ℕ) :
    (∫ c : ℝ in 0..1, c^k * (1-c)^l) = (k! : ℝ) * l! / ((k+l+1)! : ℝ) := by
  have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (k:ℂ)+1) (t := (l:ℂ)+1) (by simp; positivity) (by simp; positivity)
  rw [show (k:ℂ)+1+(l+1) = ((k+l+1 : ℕ) : ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at hb
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at hb
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [eq_div_iff (by exact_mod_cast (Nat.factorial_pos (k+l+1)).ne'), mul_comm]
  exact hb.symm

theorem urn_and_secret (x : ℕ → Bool) (n k : ℕ) (hk : heads x n = k) :
    k ≤ n ∧ chance x n = 1 / (((n:ℝ)+1) * n.choose k) ∧
    1 / (((n:ℝ)+1) * n.choose k) = ∫ c : ℝ in 0..1, c^k * (1-c)^(n-k) ∧
    chance x n = ∫ c in (0:ℝ)..1, fixed x n c := by
  subst k
  have he : chance x n = ∫ c : ℝ in 0..1, c^heads x n * (1-c)^(n-heads x n) := by
    rw [beta, Nat.add_sub_of_le (le x n), factorial]
  refine ⟨le x n, row x n, (row x n).symm.trans he, ?_⟩
  simp_rw [fixed_eq]
  exact he

lemma formula (x : ℕ → Bool) (n : ℕ) :
    fortune x n = 2^n / (((n:ℝ)+1) * n.choose (heads x n)) := by
  rw [fortune, prod_mul_distrib, prod_const, card_range, ← chance, row, mul_one_div]

lemma nine (x : ℕ → Bool) (hx : heads x 12 = 9) :
    fortune x 12 = 4096 / 2860 ∧ |fortune x 12 - 1.43| < 0.005 := by
  rw [formula, hx, show Nat.choose 12 9 = 220 by decide]
  norm_num

