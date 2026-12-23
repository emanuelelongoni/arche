import Mathlib

namespace Arche.Lessons.CodesAndInformation.Ball
open Finset
noncomputable section

def entropy (p : ℝ) :=
  p * (Real.log (1/p) / Real.log 2) + (1-p) * (Real.log (1/(1-p)) / Real.log 2)

lemma mass (n t i : ℕ) (hi : i ≤ t) (ht : t ≤ n) (p : ℝ)
    (hp : 0 ≤ p) (hle : p ≤ 1-p) :
    p^t * (1-p)^(n-t) ≤ p^i * (1-p)^(n-i) := by
  calc
    _ = p^i * p^(t-i) * (1-p)^(n-t) := by rw [← pow_add, Nat.add_sub_of_le hi]
    _ ≤ p^i * (1-p)^(t-i) * (1-p)^(n-t) := by have hq := hp.trans hle; gcongr
    _ = _ := by rw [mul_assoc, ← pow_add, show t-i+(n-t) = n-i by omega]

lemma total (n t : ℕ) (ht : t ≤ n) (p : ℝ)
    (hp : 0 ≤ p) (hle : p ≤ 1-p) :
    (∑ i ∈ range (t+1), (n.choose i : ℝ)) * (p^t * (1-p)^(n-t)) ≤ 1 := by
  have hq : 0 ≤ 1-p := hp.trans hle
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ range (t+1), p^i * (1-p)^(n-i) * (n.choose i : ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (mass n t i (by simp at hi; omega) ht p hp hle)
        (by positivity)
    _ ≤ ∑ i ∈ range (n+1), p^i * (1-p)^(n-i) * (n.choose i : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
    _ = 1 := by rw [← add_pow]; simp

lemma identify (n t : ℕ) (ht : t ≤ n) (p : ℝ)
    (hp : 0 < p) (hq : 0 < 1-p) (he : (n : ℝ)*p = t) :
    (2:ℝ)^((n:ℝ)*entropy p) * (p^t * (1-p)^(n-t)) = 1 := by
  apply Real.log_injOn_pos (by simp; positivity) (by simp)
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_one, Nat.cast_sub ht, ← he]
  unfold entropy
  rw [one_div, one_div, Real.log_inv, Real.log_inv]
  field_simp
  ring

/-- prob.codes.ball.proof. Sum the biased coin masses through the threshold. -/
theorem certify (n t : ℕ) (hn : 1 ≤ n) (ht : 2*t ≤ n) :
    (∑ i ∈ range (t+1), (n.choose i : ℝ)) ≤
      (2:ℝ)^((n:ℝ)*entropy ((t:ℝ)/n)) := by
  by_cases hz : t = 0
  · simp [hz, entropy]
  let p := (t:ℝ)/n
  have hp : 0 < p := by unfold p; positivity
  have hle : p ≤ 1-p := by
    have h : (2:ℝ)*t ≤ n := by exact_mod_cast ht
    unfold p
    have : (0:ℝ) < n := by positivity
    field_simp
    linarith
  have hq := hp.trans_le hle
  have he : (n:ℝ)*p = t := mul_div_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < p^t * (1-p)^(n-t) by positivity)
  rw [identify n t (by omega) p hp hq he]
  exact total n t (by omega) p hp.le hle
end
end Arche.Lessons.CodesAndInformation.Ball
