import Arche.Lessons.GammaFunction.EulerMaclaurin
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter Topology MeasureTheory Set
open Arche.Lessons.GammaFunction.EulerMaclaurin (Smooth coeff boundary rem summation)
namespace Arche.Lessons.Examples.EulerConstant
noncomputable section

/-- The `j`-th derivative of `1/x`. -/
def recip (j : ℕ) (x : ℝ) : ℝ := (-1)^j * j.factorial * (x^(j+1))⁻¹

lemma recip_deriv (j : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (recip j) (recip (j+1) x) x := by
  refine HasDerivAt.congr_deriv (f := recip j)
    (((hasDerivAt_pow (j+1) x).inv (pow_ne_zero _ hx)).const_mul ((-1)^j * (j.factorial : ℝ))) ?_
  rw [recip, Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

lemma smooth {n : ℕ} (hn : 1 ≤ n) (N : ℕ) : Smooth recip 4 ((n : ℤ) : ℝ) ((n : ℤ) + N) := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have ne {x : ℝ} (h : ((n : ℤ) : ℝ) ≤ x) : x ≠ 0 := (pos.trans_le (by simpa using h)).ne'
  exact ⟨fun j _ x hx => (recip_deriv j (ne hx.1)).continuousAt.continuousWithinAt,
    fun j _ x hx => recip_deriv j (ne hx.1.le)⟩

/-- `B₄(x) = x²(1-x)² - 1/30`. -/
lemma four (x : ℝ) : bernoulliFun 4 x = x^2*(1-x)^2 - 1/30 := by
  simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_two,
    bernoulli_three, bernoulli_four, Nat.choose]
  ring

/-- So `|B₄| ≤ 1/30` on `[0,1]`. -/
lemma four_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |bernoulliFun 4 x| ≤ 1/30 := by
  have a : 0 ≤ x*(1-x) := mul_nonneg h0 (by linarith)
  have b : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
  rw [four, abs_le, show x^2*(1-x)^2 = (x*(1-x))^2 by ring]
  constructor <;> nlinarith [sq_nonneg (x*(1-x))]

/-- The remainder. -/
def R (n : ℕ) : ℝ := -∫ x in Ioi (n : ℝ), bernoulliFun 4 (Int.fract x) / x^5

lemma fract_bound (x : ℝ) (hx : 0 < x) :
    ‖bernoulliFun 4 (Int.fract x) / x^5‖ ≤ 1/30 * x^(-5 : ℝ) := by
  rw [Real.rpow_neg hx.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_div,
    Real.norm_eq_abs, norm_pow, Real.norm_eq_abs x, abs_of_pos hx, div_eq_mul_inv]
  gcongr
  exact four_bound (Int.fract_nonneg x) (Int.fract_lt_one x).le

lemma major {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun x : ℝ => 1/30 * x^(-5 : ℝ)) (Ioi (n : ℝ)) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num) (by exact_mod_cast hn)).const_mul _

lemma integrable {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun x : ℝ => bernoulliFun 4 (Int.fract x) / x^5) (Ioi (n : ℝ)) := by
  refine (major hn).mono' ?_ ?_
  · exact (((continuous_bernoulliFun 4).measurable.comp measurable_fract).div
      (measurable_id.pow_const 5)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact fract_bound x ((Nat.cast_nonneg n).trans_lt hx)

lemma R_bound {n : ℕ} (hn : 1 ≤ n) : |R n| ≤ 1/(120*(n : ℝ)^4) := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [R, abs_neg]
  refine (norm_integral_le_of_norm_le (f := fun x : ℝ => bernoulliFun 4 (Int.fract x) / x^5)
    (major hn) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact fract_bound x (pos.trans hx)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) pos,
      show (-5 : ℝ)+1 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg pos.le, Real.rpow_natCast]
    field_simp; norm_num

/-- The formula of Euler and Maclaurin on `[n, n+N]` with `m = 4`. -/
lemma finite {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    ((harmonic (n+N) : ℚ) : ℝ) - Real.log ((n+N : ℕ) : ℝ) = (harmonic n : ℚ) - Real.log n +
      (boundary recip 4 ((n+N : ℕ) : ℝ) - boundary recip 4 n) -
      ∫ x in (n : ℝ)..((n+N : ℕ) : ℝ), bernoulliFun 4 (Int.fract x) / x^5 := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := summation (n : ℤ) N (by norm_num) (smooth hn N)
  have sum : ((harmonic (n+N) : ℚ) : ℝ) = (harmonic n : ℚ) +
      ∑ i ∈ Finset.range N, recip 0 (((n : ℤ) : ℝ)+i+1) := by
    simp only [harmonic, Finset.sum_range_add]
    push_cast
    simp [recip]
  have log : ∫ x in (n : ℝ)..((n+N : ℕ) : ℝ), recip 0 x =
      Real.log ((n+N : ℕ) : ℝ) - Real.log n := by
    have p : (0 : ℝ) < ((n+N : ℕ) : ℝ) := by positivity
    rw [← Real.log_div p.ne' pos.ne', ← integral_inv_of_pos pos p]
    simp [recip]
  have rest : coeff 4 * ∫ x in (n : ℝ)..((n+N : ℕ) : ℝ), rem recip 4 x =
      ∫ x in (n : ℝ)..((n+N : ℕ) : ℝ), bernoulliFun 4 (Int.fract x) / x^5 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [coeff, rem, recip, Nat.factorial]
    ring
  rw [Int.cast_natCast, ← Nat.cast_add] at h
  simp only [Int.cast_natCast] at sum
  rw [log, rest] at h
  linarith

lemma boundary_eq (x : ℝ) :
    boundary recip 4 x = 1/2*x⁻¹ - 1/12*(x^2)⁻¹ + 1/120*(x^4)⁻¹ := by
  simp only [boundary, Finset.sum_range_succ, Finset.sum_range_zero, coeff, recip]
  norm_num [bernoulli_one, bernoulli_two, bernoulli_four, Nat.factorial,
    show bernoulli 3 = 0 from bernoulli_eq_zero_of_odd (by decide) (by norm_num)]
  ring

/-- `N → ∞`. -/
theorem formula {n : ℕ} (hn : 1 ≤ n) :
    Real.eulerMascheroniConstant = (harmonic n : ℚ) - Real.log n - 1/(2*n) + 1/(12*(n : ℝ)^2)
      - 1/(120*(n : ℝ)^4) + R n := by
  have up : Tendsto (fun N : ℕ => ((n+N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun N => Nat.le_add_left N n) tendsto_id)
  have l := Real.tendsto_harmonic_sub_log.comp
    (tendsto_atTop_mono (fun N => Nat.le_add_left N n) tendsto_id)
  have b : Tendsto (fun N : ℕ => boundary recip 4 ((n+N : ℕ) : ℝ)) atTop (𝓝 0) := by
    simp only [boundary_eq]
    have p (k : ℕ) (hk : k ≠ 0) : Tendsto (fun N : ℕ => (((n+N : ℕ) : ℝ)^k)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop hk).comp up).inv_tendsto_atTop
    have p1 := p 1 one_ne_zero
    simp only [pow_one] at p1
    simpa only [mul_zero, sub_zero, add_zero] using ((p1.const_mul (1/2)).sub ((p 2 two_ne_zero).const_mul (1/12))).add
      ((p 4 four_ne_zero).const_mul (1/120))
  have i := intervalIntegral_tendsto_integral_Ioi (n : ℝ) (integrable hn) up
  have r := ((b.sub_const (boundary recip 4 n)).const_add ((harmonic n : ℚ) - Real.log n)).sub i
  have e := tendsto_nhds_unique l (r.congr fun N => (finite hn N).symm)
  rw [e, boundary_eq, R]
  ring

/-- ana.gamma.eg-euler-constant. The formula with the remainder for each `n ≥ 1`, the form of `B₄`
and the bounds, and the numbers for `n = 10`. -/
theorem example_euler_constant :
    Tendsto (fun n : ℕ => ((harmonic n : ℚ) : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) ∧
    (∀ n : ℕ, 1 ≤ n → Real.eulerMascheroniConstant = (harmonic n : ℚ) - Real.log n - 1/(2*n)
        + 1/(12*(n : ℝ)^2) - 1/(120*(n : ℝ)^4)
        + -∫ x in Ioi (n : ℝ), bernoulliFun 4 (Int.fract x) / x^5) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, bernoulliFun 4 x = x^2*(1-x)^2 - 1/30 ∧ |bernoulliFun 4 x| ≤ 1/30) ∧
    (∀ n : ℕ, 1 ≤ n → |-∫ x in Ioi (n : ℝ), bernoulliFun 4 (Int.fract x) / x^5|
        ≤ 1/(120*(n : ℝ)^4)) ∧
    harmonic 10 = 7381/2520 ∧
    (2.92896825 ≤ (7381/2520 : ℝ) ∧ (7381/2520 : ℝ) < 2.92896826) ∧
    (2.30258509 ≤ Real.log 10 ∧ Real.log 10 < 2.30258510) ∧
    (0.5772148 < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 0.5772165) ∧
    (0.626 ≤ ((harmonic 10 : ℚ) : ℝ) - Real.log 10 ∧
      ((harmonic 10 : ℚ) : ℝ) - Real.log 10 < 0.627) := by
  have H : harmonic 10 = 7381/2520 := by norm_num [harmonic, Finset.sum_range_succ]
  have l : 2.3025850926 < Real.log 10 ∧ Real.log 10 < 2.3025850936 := by
    rw [Real.log_ten_eq]
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9,
      Real.log_five_lt_d9]
  have f := formula (n := 10) (by norm_num)
  have r := abs_le.mp (R_bound (n := 10) (by norm_num))
  rw [H] at f
  push_cast at f r
  norm_num at f r
  refine ⟨Real.tendsto_harmonic_sub_log, fun n hn => formula hn, fun x hx => ⟨four x,
    four_bound hx.1 hx.2⟩, fun n hn => R_bound hn, H, by norm_num, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ?_⟩
  rw [H]; push_cast
  constructor <;> linarith

end
end Arche.Lessons.Examples.EulerConstant

