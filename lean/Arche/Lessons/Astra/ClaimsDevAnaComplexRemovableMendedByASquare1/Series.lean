import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare1.Series
open Complex Finset
open scoped Real
noncomputable section

def q : ℝ := -2 + Real.sqrt 3
def w (t : ℝ) : ℂ := Complex.exp (t * I)

lemma root_bounds : 1.73 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.74 := by
  constructor <;> nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma q_bounds : 0.26 < |q| ∧ |q| < 0.27 := by
  unfold q
  rw [abs_of_neg (by linarith [root_bounds.2])]
  constructor <;> linarith [root_bounds.1,root_bounds.2]

lemma qsmall : ‖(q : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs]; linarith [q_bounds.2]
lemma qne : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mp (by linarith [q_bounds.1]))
lemma w_norm (t) : ‖w t‖ = 1 := by simp [w]
lemma inside {z : ℂ} (hz : ‖z‖ = 1) : ‖q * z‖ < 1 := by rw [norm_mul,hz,mul_one]; exact qsmall
lemma den {z : ℂ} (hz : ‖z‖ = 1) : 1 - q * z ≠ 0 := by
  intro h
  exact (inside hz).ne (by rw [← sub_eq_zero.mp h,norm_one])

def F (z : ℂ) := (1 - q*z)⁻¹ + (1 - q*z⁻¹)⁻¹ - 1

lemma formula (t : ℝ) :
    F (w t) = (Real.sqrt 3 : ℂ) / (2 + (Real.cos t : ℂ)) := by
  have rel : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have poly : (q : ℂ)^2 + 4*q + 1 = 0 := by
    unfold q
    push_cast
    linear_combination rel
  have poly' : 1 - (q : ℂ)^2 = -2*q*(Real.sqrt 3 : ℂ) := by
    unfold q
    push_cast
    linear_combination rel
  have cs : (Real.cos t : ℂ) = (w t + (w t)⁻¹)/2 := by
    rw [ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
    rfl
  have nz : (2:ℂ) + Real.cos t ≠ 0 := by
    exact_mod_cast (show (2:ℝ) + Real.cos t ≠ 0 by linarith [Real.neg_one_le_cos t])
  have hz := w_norm t
  have one : w t * (w t)⁻¹ = 1 := mul_inv_cancel₀ (by exact Complex.exp_ne_zero _)
  have prod : (1 - (q:ℂ)*w t)*(1 - q*(w t)⁻¹) = -2*q*(2+(Real.cos t:ℂ)) := by
    rw [cs]
    linear_combination poly + (q:ℂ)^2 * one
  unfold F
  have a := den hz
  have b := den (show ‖(w t)⁻¹‖ = 1 by simp [hz])
  apply (eq_div_iff nz).mpr
  apply mul_left_cancel₀ (show -2*(q:ℂ) ≠ 0 by exact mul_ne_zero (by norm_num) qne)
  rw [mul_left_comm, ← mul_assoc, ← prod, ← poly']
  field_simp
  linear_combination - (q:ℂ)^2 * one

def term (t : ℝ) (k : ℤ) := (q : ℂ)^k.natAbs * Complex.exp (k * (t:ℂ) * I)
lemma fourier (t : ℝ) :
    HasSum (term t) ((Real.sqrt 3 : ℂ) / (2 + (Real.cos t : ℂ))) := by
  have a : HasSum (fun n : ℕ => term t n) (1-q*w t)⁻¹ := by
    convert hasSum_geometric_of_norm_lt_one (inside (w_norm t)) using 1
    ext1 n
    simp [term,w,mul_pow,← Complex.exp_nat_mul,mul_assoc]
  have b : HasSum (fun n : ℕ => term t (-n)) (1-q*(w t)⁻¹)⁻¹ := by
    convert hasSum_geometric_of_norm_lt_one (inside (show ‖(w t)⁻¹‖ = 1 by simp [w_norm])) using 1
    ext1 n
    simp [term,w,mul_pow,← Complex.exp_nat_mul,mul_assoc,Complex.exp_neg]
  rw [← formula]
  simpa [term,F] using HasSum.of_nat_of_neg (f := term t) a b

#check circleIntegrable_sub_inv_iff
#check IsPrimitiveRoot.ne_zero
#check Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
