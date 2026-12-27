import Mathlib
open Real
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Cube
noncomputable section

def tone (n : ℕ) (x : ℝ) := sin (n*π*x)
def b (n : ℕ) := 2 * ∫ x in (0:ℝ)..1, sin (π*x)^3 * tone n x

private lemma cosine (m : ℤ) : (∫ x in (0:ℝ)..1, cos (m*π*x)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  have h : (m:ℝ)*π ≠ 0 := mul_ne_zero (by exact_mod_cast hm) pi_ne_zero
  rw [ite_eq_right hm,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => sin (m*π*x) / (m*π)) _ (by apply Continuous.intervalIntegrable; fun_prop)]
  · simp [Real.sin_int_mul_pi]
  · intro t _
    convert ((((hasDerivAt_id' t).const_mul (m*π)).sin).div_const (m*π)) using 1
    field_simp

private lemma orthog (m n : ℕ) (hm : m > 0) :
    (∫ x in (0:ℝ)..1, tone m x * tone n x) = if n = m then 1/2 else 0 := by
  have e (x : ℝ) : tone m x * tone n x =
      (cos (((m:ℤ)-n:ℤ)*π*x) - cos (((m:ℤ)+n:ℤ)*π*x))/2 := by
    push_cast
    rw [sub_mul,sub_mul,add_mul,add_mul,cos_sub,cos_add]
    unfold tone
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), cosine,cosine,
    ite_eq_right (show (m:ℤ)+n ≠ 0 by omega)]
  split_ifs <;> norm_num <;> omega

private lemma expansion (x : ℝ) : sin (π*x)^3 = 3/4*tone 1 x - 1/4*tone 3 x := by
  norm_num [tone, mul_assoc, sin_three_mul]
  ring

private lemma coeff (n : ℕ) :
    b n = if n = 1 then 3/4 else if n = 3 then -1/4 else 0 := by
  have e (x : ℝ) : sin (π*x)^3 * tone n x =
      3/4*(tone 1 x * tone n x) - 1/4*(tone 3 x * tone n x) := by
    rw [expansion]
    ring
  unfold b
  simp_rw [e]
  rw [intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; unfold tone; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold tone; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    orthog _ _ (by decide), orthog _ _ (by decide)]
  split_ifs <;> norm_num
  omega

theorem certificate :
    b 1 = 3/4 ∧ b 2 = 0 ∧ b 3 = -1/4 ∧ b 4 = 0 ∧
    (∀ n ≥ 4, b n = 0) ∧ ∀ x, sin (π*x)^3 = b 1 * tone 1 x + b 3 * tone 3 x := by
  refine ⟨by norm_num [coeff],by norm_num [coeff],by norm_num [coeff],by norm_num [coeff],?_,?_⟩
  · intro n hn
    rw [coeff, ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro x
    rw [expansion]
    norm_num [coeff]
    ring
end
end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Cube
