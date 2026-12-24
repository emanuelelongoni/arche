import Mathlib

namespace Arche.Lessons.Approximation.Exponential

open Nat Real Finset
noncomputable section

private def remn (x : ℝ) (n : ℕ) :=
  (n.factorial:ℝ) * (exp x - ∑ k ∈ range (n+1), x^k / k.factorial)

private lemma series (x : ℝ) : HasSum (fun k : ℕ => x^k / k.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma integralPart (x : ℤ) (n : ℕ) :
    ∃ z : ℤ, (n.factorial:ℝ)*exp x - remn x n = z := by
  unfold remn
  rw [mul_sub,sub_sub_cancel,mul_sum]
  let d (k : ℕ) := n.factorial / k.factorial
  refine ⟨∑ k ∈ range (n+1), (d k:ℤ)*x^k,?_⟩
  push_cast
  apply sum_congr rfl
  intro k hk
  have e : (d k:ℝ)*k.factorial = n.factorial := by
    exact_mod_cast Nat.div_mul_cancel (factorial_dvd_factorial (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [← e]; field_simp

-- The shifted term j = 1 already gives strict comparison (the second omitted term).
private lemma positiveTail (n : ℕ) (hn : 0 < n) :
    0 < remn 1 n ∧ remn 1 n < 1 / (n:ℝ) := by
  have N : (0:ℝ) < n := by positivity
  let f (j : ℕ) := (n.factorial:ℝ) / (j+(n+1)).factorial
  have hf : HasSum f (remn 1 n) := by
    simpa [f,remn,div_eq_mul_inv] using
      ((hasSum_nat_add_iff' (n+1)).mpr (series 1)).mul_left (n.factorial:ℝ)
  let r : ℝ := 1 / (n+1:ℝ)
  have hr : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hg := (hasSum_geometric_of_lt_one (by unfold r; positivity) hr).mul_left r
  have bound (j : ℕ) : f j ≤ r*r^j := by
    unfold f r
    rw [← _root_.pow_succ',one_div,inv_pow,← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,show j+(n+1) = n+(j+1) by omega]
    exact_mod_cast factorial_mul_pow_le_factorial
  have strict : f 1 < r*r^1 := by
    unfold f r
    rw [show 1+(n+1) = n+1+1 by omega,factorial_succ,factorial_succ]
    push_cast
    field_simp
    linarith
  rw [← hf.tsum_eq]
  refine ⟨hf.summable.tsum_pos (fun i => by unfold f; positivity) 0 (by unfold f; positivity),?_⟩
  apply lt_of_lt_of_eq (hf.summable.tsum_lt_tsum bound strict hg.summable)
  rw [hg.tsum_eq]
  unfold r
  field_simp
  ring_nf
  exact mul_inv_cancel₀ N.ne'

private lemma negativeTail (n : ℕ) (hn : 0 < n) (he : Even n) :
    -(1 / (n:ℝ)) < remn (-1) n ∧ remn (-1) n < 0 := by
  let u (k : ℕ) := 1 / (k.factorial:ℝ)
  have anti : Antitone u := fun i j h => one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast factorial_le h)
  have limit : Filter.Tendsto (fun m => ∑ i ∈ range m, (-1:ℝ)^i*u i)
      Filter.atTop (nhds (exp (-1))) := by
    simpa [u,div_eq_mul_inv] using (series (-1)).tendsto_sum_nat
  obtain ⟨k,hk⟩ := he
  have lo := anti.alternating_series_le_tendsto limit (k+1)
  have hi := anti.tendsto_le_alternating_series limit (k+1)
  rw [show 2*(k+1) = n+1+1 by omega,sum_range_succ] at lo
  rw [show 2*(k+1) = n+1+1 by omega,sum_range_succ,sum_range_succ] at hi
  have sign : (-1:ℝ)^n = 1 := (show Even n from ⟨k,hk⟩).neg_one_pow
  simp only [u,mul_one_div,pow_succ,sign,one_mul,neg_mul,neg_neg,neg_div] at lo hi
  have dec : 1 / ((n+1+1).factorial:ℝ) < 1 / (n+1).factorial := by
    apply one_div_lt_one_div_of_lt (by positivity)
    rw [factorial_succ (n+1)]
    push_cast
    nlinarith [show (0:ℝ) < (n+1).factorial by positivity]
  unfold remn
  constructor
  · have lower : -(1 / (n+1:ℝ)) ≤
        (n.factorial:ℝ)*(exp (-1) - ∑ i ∈ range (n+1), (-1:ℝ)^i / i.factorial) := by
      have e : (n.factorial:ℝ)*(1/(n+1).factorial) = 1/(n+1:ℝ) := by
        rw [factorial_succ]; push_cast; field_simp
      rw [← e,← mul_neg]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    exact lt_of_lt_of_le (neg_lt_neg (one_div_lt_one_div_of_lt (by positivity) (by linarith))) lower
  · exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

private lemma impossible (z : ℤ) (h : (0:ℝ) < z) (u : (z:ℝ) < 1) : False := by
  have : 0 < z := by exact_mod_cast h
  have : z < 1 := by exact_mod_cast u
  omega

/-- nt.approx.e.proof. Remove the integral initial segment at the denominator. -/
theorem eIrrational : Irrational (exp 1) := by
  rintro ⟨r,hr⟩
  obtain ⟨a,ha⟩ := dvd_factorial r.den_pos le_rfl
  have full : (r.den.factorial:ℝ)*exp 1 = (a:ℝ)*r.num := by
    rw [ha,← hr]; push_cast
    rw [mul_comm (r.den:ℝ),mul_assoc]
    congr 1; exact_mod_cast r.den_mul_eq_num
  obtain ⟨z,hz⟩ := integralPart 1 r.den
  rw [Int.cast_one,full] at hz
  obtain ⟨lo,hi⟩ := positiveTail _ r.den_pos
  have ub : 1 / (r.den:ℝ) ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast r.den_pos)
  apply impossible ((a:ℤ)*r.num-z) <;> push_cast <;> linarith

/-- nt.approx.e-squared.proof. The two tails exclude every integral equation with nonzero
leading coefficient, by first excluding rationality. -/
theorem eSquared : Irrational (exp 1 ^ 2) ∧
    ∀ a b : ℤ, a ≠ 0 → (a:ℝ)*exp 1 ^ 2 ≠ b := by
  have irr : Irrational (exp 1 ^ 2) := by
    rintro ⟨r,hr⟩
    let a := r.den
    let b := r.num
    have ha : (0:ℝ) < a := by exact_mod_cast r.den_pos
    have eq : (a:ℝ)*exp 1 ^ 2 = b := by
      rw [← hr]; exact_mod_cast r.den_mul_eq_num
    have hb : (0:ℝ) < b := by rw [← eq]; positivity
    have e : (a:ℝ)*exp 1 = b*exp (-1) := by
      rw [Real.exp_neg,← eq]; field_simp
    let n := 2*(a+b.toNat)
    have ap : 0 < a := r.den_pos
    have bp : 0 < b := by exact_mod_cast hb
    have hn : 0 < n := by unfold n; omega
    have big : (a:ℝ)+b ≤ n := by
      exact_mod_cast (show (a:ℤ)+b ≤ n by unfold n; omega)
    obtain ⟨rp,ru⟩ := positiveTail n hn
    obtain ⟨sl,su⟩ := negativeTail n hn (even_two_mul _)
    obtain ⟨i,hi⟩ := integralPart 1 n
    obtain ⟨j,hj⟩ := integralPart (-1) n
    push_cast at hi hj
    have intEq : (↑(b*j-(a:ℤ)*i):ℝ) = a*remn 1 n - b*remn (-1) n := by
      push_cast
      rw [← hi,← hj]
      linear_combination -(n.factorial:ℝ)*e
    apply impossible (b*j-(a:ℤ)*i)
    · rw [intEq]; exact sub_pos.mpr ((mul_neg_of_pos_of_neg hb su).trans (mul_pos ha rp))
    rw [intEq]
    have ub : ((a:ℝ)+b)/n ≤ 1 := (div_le_one (by positivity)).mpr big
    apply lt_of_lt_of_le _ ub
    rw [div_eq_mul_one_div]
    linarith [mul_lt_mul_of_pos_left ru ha,mul_lt_mul_of_pos_left sl hb]
  refine ⟨irr,fun a b ha e => irr.ne_rational b a ?_⟩
  exact (eq_div_iff (by exact_mod_cast ha : (a:ℝ) ≠ 0)).mpr (by rwa [mul_comm])

end
end Arche.Lessons.Approximation.Exponential
