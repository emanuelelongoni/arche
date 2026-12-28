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
  rw [mul_left_comm, ← prod, ← poly']
  generalize he : w t = z at *
  generalize hz2 : z⁻¹ = y at *
  field_simp
  linear_combination - (q:ℂ)^2 * one

def term (t : ℝ) (k : ℤ) := (q : ℂ)^k.natAbs * Complex.exp (k * (t:ℂ) * I)
lemma fourier (t : ℝ) :
    HasSum (term t) ((Real.sqrt 3 : ℂ) / (2 + (Real.cos t : ℂ))) := by
  have a : HasSum (fun n : ℕ => term t n) (1-q*w t)⁻¹ := by
    convert hasSum_geometric_of_norm_lt_one (inside (w_norm t)) using 1
    ext1 n
    simp [term,w,mul_pow,← Complex.exp_natCast_mul,mul_assoc]
  have b : HasSum (fun n : ℕ => term t (-n)) (1-q*(w t)⁻¹)⁻¹ := by
    convert hasSum_geometric_of_norm_lt_one (inside (show ‖(w t)⁻¹‖ = 1 by simp [w_norm])) using 1
    ext1 n
    simp [term,w,mul_pow,← Complex.exp_natCast_mul,mul_assoc,Complex.exp_neg]
  rw [← formula]
  simpa [term,F] using HasSum.of_nat_of_neg (f := term t) a b

lemma qpow {n : ℕ} (hn : 0 < n) : |q|^n < 1 :=
  pow_lt_one₀ (abs_nonneg q) (by linarith [q_bounds.2]) hn.ne'
lemma qden {n : ℕ} (hn : 0 < n) : 0 < 1 - q^n := by
  have h := qpow hn
  rw [← abs_pow] at h
  linarith [le_abs_self (q^n)]
lemma complex_den {n : ℕ} (hn : 0 < n) : 1 - (q:ℂ)^n ≠ 0 := by
  exact_mod_cast (qden hn).ne'

lemma filterSum {n : ℕ} (hn : 0 < n) {z : ℂ} (h : IsPrimitiveRoot z n) :
    (∑ j ∈ range n, (1 - (q:ℂ)*z^j)⁻¹) = n / (1-(q:ℂ)^n) := by
  apply (eq_div_iff (complex_den hn)).mpr
  rw [Finset.sum_mul]
  have step (j : ℕ) : (1 - (q:ℂ)*z^j)⁻¹ * (1-(q:ℂ)^n) =
      ∑ k ∈ range n, ((q:ℂ)*z^j)^k := by
    have eq : (1-(q:ℂ)^n) = (1-(q:ℂ)*z^j) * ∑ k ∈ range n, ((q:ℂ)*z^j)^k := by
      rw [mul_comm,← neg_sub ((q:ℂ)*z^j),mul_neg,geom_sum_mul,mul_pow,
        ← pow_mul,mul_comm j n,pow_mul,h.pow_eq_one,one_pow,mul_one,neg_sub]
    have ne : 1-(q:ℂ)*z^j ≠ 0 := by
      intro e
      have b := congrArg (· ^ n) (sub_eq_zero.mp e)
      rw [one_pow,mul_pow,← pow_mul,mul_comm j n,pow_mul,h.pow_eq_one,one_pow,mul_one] at b
      exact complex_den hn (sub_eq_zero.mpr b)
    rw [eq,inv_mul_cancel_left₀ ne]
  simp_rw [step]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · simp
  intro k hk ne
  have e (j : ℕ) : ((q:ℂ)*z^j)^k = (q:ℂ)^k * (z^k)^j := by rw [mul_pow,← pow_mul,mul_comm j,pow_mul]
  simp_rw [e, ← Finset.mul_sum]
  have hk1 : z^k ≠ 1 := fun eq => (Nat.le_of_dvd (Nat.pos_of_ne_zero ne)
    ((h.pow_eq_one_iff_dvd k).mp eq)).not_gt (mem_range.mp hk)
  have hs : ∑ j ∈ range n, (z^k)^j = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hk1)
    rw [geom_sum_mul,← pow_mul,mul_comm k n,pow_mul,h.pow_eq_one,one_pow,sub_self,zero_mul]
  rw [hs,mul_zero]

def avg (n : ℕ) : ℝ := (∑ j ∈ range n, 1 / (2 + Real.cos (2*π*j/n))) / n

lemma average (n : ℕ) (hn : 0 < n) :
    avg n = (1+q^n)/(Real.sqrt 3*(1-q^n)) := by
  let z := Complex.exp (2 * π * I / n)
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  have point (j : ℕ) : (Real.sqrt 3 : ℂ) * ↑(1 / (2 + Real.cos (2*π*j/n)) : ℝ) =
      (1 - (q:ℂ)*z^j)⁻¹ + (1 - q*(z⁻¹)^j)⁻¹ - 1 := by
    have e : w (2*π*j/n) = z^j := by
      unfold w z
      rw [← Complex.exp_natCast_mul]
      push_cast
      congr 1
      ring
    rw [inv_pow, ← e]
    change _ = F (w (2*π*j/n))
    rw [formula]
    push_cast
    ring
  apply Complex.ofReal_injective
  unfold avg
  rw [ofReal_div,ofReal_sum]
  have hsum := Finset.sum_congr (s₁ := range n) rfl (fun j _ => point j)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,filterSum hn hz,filterSum hn hz.inv] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul,mul_one] at hsum
  push_cast at hsum ⊢
  have sn : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 3 ≠ 0 by positivity)
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have dd := complex_den hn
  field_simp
  field_simp at hsum
  linear_combination hsum

lemma error (n : ℕ) (hn : 0 < n) :
    |avg n - 1/Real.sqrt 3| = 2*|q|^n / (Real.sqrt 3*(1-q^n)) := by
  rw [average n hn]
  have sd : 0 < Real.sqrt 3 := by positivity
  have dd := qden hn
  rw [show (1+q^n)/(Real.sqrt 3*(1-q^n))-1/Real.sqrt 3 =
    2*q^n/(Real.sqrt 3*(1-q^n)) by field_simp;ring,
    abs_div, abs_of_pos (mul_pos sd dd), abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma accuracy :
    |avg 11 - 1/Real.sqrt 3| < 1/10^6 ∧ 1/10^6 < |avg 10 - 1/Real.sqrt 3| := by
  have lo := q_bounds.1
  have hi := q_bounds.2
  have h11 : |q|^11 ≤ 0.27^11 := by gcongr
  have h10 : (0.26:ℝ)^10 ≤ |q|^10 := by gcongr
  have h10' : |q|^10 ≤ 0.27^10 := by gcongr
  have h1 : 0.99 ≤ 1-q^11 := by rw [← abs_pow] at h11; linarith [le_abs_self (q^11)]
  have h2 : 1-q^10 ≤ 1.01 := by rw [← abs_pow] at h10'; linarith [neg_le_abs (q^10)]
  have sd : 0 < Real.sqrt 3 := by positivity
  constructor
  · rw [error 11 (by decide), div_lt_iff₀ (mul_pos sd (qden (by decide)))]
    have d := mul_le_mul root_bounds.1.le h1 (by norm_num) sd.le
    linarith
  · rw [error 10 (by decide), lt_div_iff₀ (mul_pos sd (qden (by decide)))]
    have d := mul_le_mul root_bounds.2.le h2 (qden (by decide)).le (by norm_num)
    linarith

theorem certificate :
    (∀ t : ℝ, HasSum (term t) ((Real.sqrt 3 : ℂ) / (2 + (Real.cos t : ℂ)))) ∧
    (∀ n : ℕ, 0 < n → avg n = (1+q^n)/(Real.sqrt 3*(1-q^n))) ∧
    |avg 11 - 1/Real.sqrt 3| < 1/10^6 ∧ 1/10^6 < |avg 10 - 1/Real.sqrt 3| :=
  ⟨fourier,average,accuracy⟩

lemma outside : 1 < ‖(q:ℂ)⁻¹‖ := by
  rw [norm_inv]
  exact one_lt_inv₀ (norm_pos_iff.mpr qne) |>.mpr qsmall

def poles (z : ℂ) := (z - q)⁻¹ - (z - (q:ℂ)⁻¹)⁻¹

lemma contour : circleIntegral poles 0 1 = 2 * π * I := by
  have a : (q:ℂ) ∈ Metric.ball (0:ℂ) 1 := by simpa [Metric.mem_ball] using qsmall
  have b : DifferentiableOn ℂ (fun z : ℂ => (z - (q:ℂ)⁻¹)⁻¹) (Metric.closedBall 0 1) := by
    refine (differentiableOn_id.sub (differentiableOn_const _)).inv ?_
    intro z hz
    apply sub_ne_zero.mpr
    intro e
    subst z
    exact outside.not_ge (by simpa [Metric.mem_closedBall] using hz)
  have i : CircleIntegrable (fun z : ℂ => (z - (q:ℂ))⁻¹) 0 1 :=
    circleIntegrable_sub_inv_iff.mpr (.inr (by simp; linarith [q_bounds.2]))
  have j : CircleIntegrable (fun z : ℂ => (z - (q:ℂ)⁻¹)⁻¹) 0 1 :=
    circleIntegrable_sub_inv_iff.mpr (.inr (by simp; linarith [q_bounds.2]))
  unfold poles
  rw [circleIntegral.integral_sub i j,circleIntegral.integral_sub_inv_of_mem_ball a,
    (b.diffContOnCl_ball subset_rfl).circleIntegral_eq_zero zero_le_one, sub_zero]

lemma partial_fractions (t : ℝ) : w t * poles (w t) = F (w t) := by
  let z := w t
  have wz : ‖z‖ = 1 := w_norm _
  have a := den wz
  have b := den (show ‖z⁻¹‖ = 1 by simp [wz])
  have c : z - q ≠ 0 := sub_ne_zero.mpr fun e => qsmall.ne ((congrArg norm e.symm).trans wz)
  have d : z - (q:ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr fun e =>
    outside.ne' ((congrArg norm e.symm).trans wz)
  have zne : z ≠ 0 := Complex.exp_ne_zero _
  change z * poles z = F z
  unfold poles F
  have h : z * (z - q)⁻¹ = (1 - q*z⁻¹)⁻¹ := by
    rw [← div_eq_mul_inv, ← inv_div, sub_div, div_self zne, div_eq_mul_inv]
  have g : z * (z - (q:ℂ)⁻¹)⁻¹ = 1 - (1 - q*z)⁻¹ := by
    apply mul_right_cancel₀ d
    rw [mul_assoc,inv_mul_cancel₀ d,mul_one,sub_mul, one_mul]
    apply mul_left_cancel₀ a
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ a,one_mul]
    have := qne
    field_simp
    ring
  rw [mul_sub,h,g]
  ring

theorem integral : (∫ t : ℝ in 0..2*π, 1/(2 + Real.cos t)) = 2*π/Real.sqrt 3 := by
  have e (t : ℝ) : deriv (circleMap 0 1) t • poles (circleMap 0 1 t) =
      (I * (Real.sqrt 3 : ℂ)) * ↑(1 / (2 + Real.cos t) : ℝ) := by
    rw [deriv_circleMap, show circleMap 0 1 t = w t by simp [circleMap,w],smul_eq_mul,
      mul_comm (w t), mul_assoc,partial_fractions,formula]
    push_cast
    ring
  have h := contour
  unfold circleIntegral at h
  simp_rw [e] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at h
  apply Complex.ofReal_injective
  rw [ofReal_div,ofReal_mul,ofReal_ofNat]
  apply mul_left_cancel₀ (show I * (Real.sqrt 3 : ℂ) ≠ 0 by
    exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by positivity)))
  rw [h, mul_assoc I, mul_div_cancel₀ _ (ofReal_ne_zero.mpr (by positivity : Real.sqrt 3 ≠ 0)),mul_comm]

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare1.Series
