import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints2.Rates

/-- Tangent of the angle to the dominant axis in orthonormal eigenvector
coordinates. Inputs are ordered by decreasing absolute eigenvalue. -/
noncomputable def tangent (a b c x y z : ℝ) (n : ℕ) :=
  Real.sqrt ((y*b^n)^2 + (z*c^n)^2) / |x*a^n|

def Rate (a b c x y z r : ℝ) :=
  Tendsto (tangent a b c x y z) atTop (𝓝 0) ∧
  Tendsto (fun n => tangent a b c x y z (n+1) / tangent a b c x y z n) atTop (𝓝 r)

lemma rate (a b c x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h₁ : |c| < |b|) (h₂ : |b| < |a|) : Rate a b c x y z (|b|/|a|) := by
  let r := |b| / |a|
  have hb : 0 < |b| := lt_of_le_of_lt (abs_nonneg _) h₁
  have ha := hb.trans h₂
  have bn := abs_pos.mp hb
  have hr : 0 < r := div_pos hb ha
  let g (n : ℕ) := Real.sqrt (y^2 + (z*(c/b)^n)^2) / |x|
  have hlim : Tendsto (fun n : ℕ => (c/b)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_div]; exact (div_lt_one hb).mpr h₁)
  have lim : Tendsto g atTop (𝓝 (|y|/|x|)) := by
    rw [← Real.sqrt_sq_eq_abs y]
    simpa [g] using
      (((tendsto_const_nhds (x := y^2)).add ((hlim.const_mul z).pow 2)).sqrt.div_const |x|)
  have eq (n : ℕ) : tangent a b c x y z n = g n * r^n := by
    unfold tangent g r
    rw [show (y*b^n)^2 + (z*c^n)^2 = (y^2 + (z*(c/b)^n)^2)*(b^n)^2 by
          rw [div_pow]; field_simp,
        Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_mul,abs_pow,abs_pow,div_pow]
    ring
  unfold Rate
  simp_rw [eq]
  constructor
  · rw [funext eq]; simpa using lim.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le ((div_lt_one ha).mpr h₂))
  · have ne : |y|/|x| ≠ 0 := by positivity
    have hg := (lim.comp (tendsto_add_atTop_nat 1)).div lim ne
    have h := hg.mul_const r
    rw [div_self ne,one_mul] at h
    apply h.congr
    intro n
    simp only [Pi.div_apply,Function.comp_apply,pow_succ]
    field_simp

lemma component (a b x y : ℝ) (n : ℕ) :
    |y*b^(n+1)| / |x*a^(n+1)| = (|y*b^n| / |x*a^n|) * (|b| / |a|) := by
  rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc x,abs_mul (y*b^n),abs_mul (x*a^n),div_mul_div_comm]

theorem corrected (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (∀ a b u v : ℝ, ∀ n : ℕ, |v*b^(n+1)| / |u*a^(n+1)| = (|v*b^n| / |u*a^n|) * (|b| / |a|)) ∧
    Rate 10 9 1 x y z (9/10) ∧
    Rate (1/1) (1/9) (1/10) z y x (1/9) ∧
    Rate (1/(10-9.95)) (1/(9-9.95)) (1/(1-9.95)) x y z (1/19) ∧
    Rate (1/(9-8)) (1/(10-8)) (1/(1-8)) y x z (1/2) ∧
    (1/19:ℝ) < 1/9 ∧ (1/9:ℝ) < 1/2 ∧ (1/2:ℝ) < 9/10 ∧
    (1/10:ℝ) ≠ 9/10 := by
  refine ⟨component,?_,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · convert rate 10 9 1 x y z hx hy (by norm_num) (by norm_num) using 1; norm_num
  · convert rate (1/1) (1/9) (1/10) z y x hz hy (by norm_num) (by norm_num) using 1; norm_num
  · convert rate (1/(10-9.95)) (1/(9-9.95)) (1/(1-9.95)) x y z hx hy
      (by norm_num) (by norm_num) using 1; norm_num
  · convert rate (1/(9-8)) (1/(10-8)) (1/(1-8)) y x z hy hx
      (by norm_num) (by norm_num) using 1; norm_num

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints2.Rates
