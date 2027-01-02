import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes1.Urn

open Nat
noncomputable section

lemma beta (k m : ℕ) :
    (∫ p in (0 : ℝ)..1, p^k * (1-p)^m) =
      (k.factorial : ℝ) * m.factorial / (k + m + 1).factorial := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div ((k : ℂ) + 1) ((m : ℂ) + 1)
    (by simp; positivity) (by simp; positivity)
  rw [show (k : ℂ) + 1 + (m + 1) = ((↑(k+m+1 : ℕ) : ℂ) + 1) by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simpa only [add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sub,
    Complex.ofReal_one] using h

-- Peel off the last draw, using the urn counts after the preceding draws.
def backward : List Bool → ℝ
  | [] => 1
  | c :: l => backward l * ((l.count c : ℝ) + 1) / ((l.length : ℝ) + 2)

def probability (l : List Bool) := backward l.reverse

lemma draw (l : List Bool) (c : Bool) :
    probability (l ++ [c]) = probability l * (((l.count c : ℝ) + 1) / (l.length + 2)) := by
  simp [probability, backward, mul_div_assoc]

lemma counts (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons c l ih => cases c <;> simp <;> omega

lemma split_draw (l : List Bool) :
    probability (l ++ [true]) + probability (l ++ [false]) = probability l := by
  have h : (l.count true : ℝ) + l.count false = l.length := by exact_mod_cast counts l
  rw [draw, draw, ← mul_add, ← add_div,
    show (l.count true : ℝ) + 1 + (l.count false + 1) = l.length + 2 by linarith,
    div_self (by positivity), mul_one]

lemma formula (l : List Bool) :
    probability l = ((l.count true).factorial : ℝ) * (l.count false).factorial /
      (l.length + 1).factorial := by
  induction l using List.reverseRecOn with
  | nil => norm_num [probability, backward]
  | append_singleton l c ih =>
    rw [draw, ih]
    cases c <;> simp [List.count_append, Nat.factorial_succ] <;> field_simp <;> ring

theorem m4 (l : List Bool) (n k : ℕ) (hn : l.length = n) (hk : l.count true = k) :
    probability l = (k.factorial : ℝ) * (n-k).factorial / (n+1).factorial ∧
    probability l = ∫ p in (0 : ℝ)..1, p^k * (1-p)^(n-k) := by
  have h := counts l
  rw [formula, hn, hk, show l.count false = n-k by omega, beta,
    show k + (n-k) = n by omega]
  exact ⟨rfl, rfl⟩

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes1.Urn
