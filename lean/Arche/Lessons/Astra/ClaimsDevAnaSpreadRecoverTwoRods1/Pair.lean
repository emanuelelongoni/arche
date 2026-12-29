import Mathlib

open Real Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Pair

def K (t x : ℝ) := exp (-x^2/(4*t))/√(4*π*t)

private lemma bend {a : ℝ} (ha : 0 < a) (b : ℝ) (hb : b = 1 ∨ b = -1) :
    ConvexOn ℝ univ (fun x : ℝ => a*x^2 + b*exp (-(a*x^2))) := by
  let d := fun x : ℝ => 2*a*x - 2*a*b*x*exp (-(a*x^2))
  let dd := fun x : ℝ => 2*a*(1+b*(2*(a*x^2)-1)*exp (-(a*x^2)))
  have D (x : ℝ) : HasDerivAt (fun x : ℝ => a*x^2) (2*a*x) x := by
    convert! ((hasDerivAt_id' x).pow 2).const_mul a using 1
    norm_num
    ring
  apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ (f' := d) (f'' := dd)
    (by fun_prop)
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    convert! (D x).add ((D x).neg.exp.const_mul b) using 1
    simp only [d,Pi.neg_apply]
    ring
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    convert! ((hasDerivAt_id' x).const_mul (2*a)).sub
      (((hasDerivAt_id' x).const_mul (2*a*b)).mul (D x).neg.exp) using 1
    simp only [dd,Pi.neg_apply]
    ring
  · intro x _
    apply mul_nonneg (by positivity : 0 ≤ 2*a)
    change 0 ≤ 1+b*(2*(a*x^2)-1)*exp (-(a*x^2))
    rw [exp_neg,← div_eq_mul_inv, ← neg_le_iff_add_nonneg,← neg_div, div_le_iff₀ (exp_pos _)]
    have h := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ a*x^2)
    rcases hb with rfl | rfl <;> nlinarith [sq_nonneg (a*x^2-1), mul_nonneg ha.le (sq_nonneg x)]

private lemma difference {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |(exp (-(a*(x-1)^2))+exp (-(a*(x+1)^2)))/2 - exp (-(a*x^2))| ≤ a := by
  have bound (b : ℝ) (h : b = 1 ∨ b = -1) := (bend ha b h).2
    (mem_univ (x-1)) (mem_univ (x+1))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have l := bound 1 (Or.inl rfl)
  have u := bound (-1) (Or.inr rfl)
  simp only [smul_eq_mul,show (1:ℝ)/2*(x-1)+1/2*(x+1)=x by ring] at l u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma ratio {t : ℝ} (ht : 0 < t) :
    ((K t (-1)+K t 1)/2)/K t 0 = exp (-1/(4*t)) := by
  have h : 0 < √(4*π*t) := by positivity
  norm_num [K]
  field_simp

theorem certificate :
    (∀ t : ℝ, 0 < t → ∀ x, |(K t (x-1)+K t (x+1))/2 - K t x| ≤ K t 0/(4*t)) ∧
    (∀ t : ℝ, 0 < t → ((K t (-1)+K t 1)/2)/K t 0 = exp (-1/(4*t))) ∧
    0.990 < ((K 25 (-1)+K 25 1)/2)/K 25 0 ∧
    ((K 25 (-1)+K 25 1)/2)/K 25 0 < 0.9901 := by
  refine ⟨?_,fun _ ht => ratio ht,?_⟩
  · intro t ht x
    have h : 0 < √(4*π*t) := by positivity
    have k (y : ℝ) : K t y = exp (-((1/(4*t))*y^2))/√(4*π*t) := by
      unfold K
      rw [show -(1/(4*t)*y^2) = -y^2/(4*t) by ring]
    rw [k (x-1),k (x+1),k x,← add_div,div_right_comm,← sub_div,abs_div,abs_of_pos h]
    apply (div_le_div_of_nonneg_right (difference (by positivity : 0 < 1/(4*t)) x) h.le).trans
    simp only [K,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero]
    rw [div_right_comm]
  · rw [ratio (by norm_num : (0:ℝ) < 25)]
    constructor
    · linarith [add_one_lt_exp (by norm_num : (-1:ℝ)/(4*25) ≠ 0)]
    · rw [neg_div,exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
      linarith [add_one_le_exp ((1:ℝ)/(4*25))]

end Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Pair
