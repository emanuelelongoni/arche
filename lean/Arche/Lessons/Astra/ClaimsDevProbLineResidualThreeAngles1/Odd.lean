import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Shared
import Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Numeric

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Odd
open Real Shared Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1

private lemma angles (x : ℝ) (hx : 0 ≤ x) :
    x - x^3/3 ≤ arctan x ∧ arctan x ≤ x - x^3/3 + x^5/5 := by
  let f (t : ℝ) := arctan t - (t - t^3/3)
  let g (t : ℝ) := (t - t^3/3 + t^5/5) - arctan t
  have df (t : ℝ) : HasDerivAt f (t^4/(1+t^2)) t := by
    convert (hasDerivAt_arctan t).sub ((hasDerivAt_id' t).sub
      ((hasDerivAt_pow 3 t).div_const 3)) using 1
    norm_num
    field_simp
    ring
  have dg (t : ℝ) : HasDerivAt g (t^6/(1+t^2)) t := by
    convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
      ((hasDerivAt_pow 5 t).div_const 5)).sub (hasDerivAt_arctan t) using 1
    norm_num
    field_simp
    ring
  have a := monotone_of_hasDerivAt_nonneg (f' := fun t => t^4/(1+t^2)) df
    (fun t => by dsimp; positivity) hx
  have b := monotone_of_hasDerivAt_nonneg (f' := fun t => t^6/(1+t^2)) dg
    (fun t => by dsimp; positivity) hx
  simpa [f,g,sub_nonneg] using And.intro a b

private lemma densityOne (x : ℝ) : pdf 1 x = 1/(1+x^2)/π := by
  rw [pdf, Nat.cast_one, show ((1:ℝ)+1)/2 = 1 by norm_num,
    Gamma_one, mul_one, Gamma_one_half_eq, mul_self_sqrt pi_pos.le, div_one, rpow_neg_one]
  ring

private lemma integralOne (b : ℝ) (hb : 0 < b) :
    (∫ x in (-b)..b, pdf 1 x) = 2 * (π/2 - arctan b⁻¹) / π := by
  have h (x : ℝ) : HasDerivAt (fun t => arctan t / π) (pdf 1 x) x := by
    rw [densityOne]
    exact (hasDerivAt_arctan x).div_const π
  have hc : Continuous (pdf 1) := by
    simp_rw [show pdf 1 = fun x => 1/(1+x^2)/π by ext x; exact densityOne x]
    fun_prop (disch := intro x; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable _ _), arctan_neg, arctan_inv_of_pos hb]
  ring

private lemma one : bracket (pdf 1) 12.71 := by
  rw [bracket, integralOne _ (by norm_num), integralOne _ (by norm_num),
    div_lt_iff₀ pi_pos, lt_div_iff₀ pi_pos]
  constructor
  · linarith [(angles (12.71-0.005)⁻¹ (by norm_num)).1, pi_lt_d6]
  · linarith [(angles (12.71+0.005)⁻¹ (by norm_num)).2, pi_gt_d6]

private lemma densityThree (x : ℝ) : pdf 3 x = 2/(π*√3) / (1+x^2/3)^2 := by
  rw [pdf, Nat.cast_ofNat, show ((3:ℝ)+1)/2 = 1+1 by norm_num,
    Gamma_add_one one_ne_zero, Gamma_one, mul_one,
    show (3:ℝ)/2 = 1/2+1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_one_half_eq, sqrt_mul pi_pos.le, rpow_neg (by positivity),
    show (1:ℝ)+1 = (↑(2:ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [show √π*√3*(1/2*√π) = π*√3/2 by
    linear_combination (√3 / 2) * sq_sqrt pi_pos.le]
  ring

private def G (x : ℝ) := (arctan (x/√3) + (x/√3)/(1+(x/√3)^2))/π

private lemma derivativeThree (x : ℝ) : HasDerivAt G (pdf 3 x) x := by
  have he := (hasDerivAt_id' x).div_const (√3)
  rw [densityThree,show x^2/3 = (x/√3)^2 by rw [div_pow,sq_sqrt (by norm_num)]]
  convert (he.arctan.add (he.div ((he.pow 2).const_add 1) (by dsimp; positivity))).div_const π using 1
  · rfl
  · norm_num
    field_simp
    ring

private lemma continuousThree : Continuous (pdf 3) := by
  rw [show pdf 3 = fun x => 2/(π*√3) / (1+x^2/3)^2 by ext x; exact densityThree x]
  fun_prop (disch := intro x; positivity)

private lemma integralThree (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (-√x)..√x, pdf 3 t) = 1 - Numeric.p x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivativeThree t)
    (continuousThree.intervalIntegrable _ _)]
  simp only [G, neg_div, arctan_neg, neg_sq, Numeric.p, sqrt_div hx,
    div_pow, sq_sqrt hx, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private lemma mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in (-a)..a, pdf 3 x) ≤ ∫ x in (-b)..b, pdf 3 x := by
  refine intervalIntegral.integral_mono_interval (neg_le_neg hab) (by linarith) hab
    (Filter.Eventually.of_forall fun x => ?_) (continuousThree.intervalIntegrable _ _)
  change 0 ≤ pdf 3 x
  rw [densityThree]
  positivity

private lemma three : bracket (pdf 3) 3.18 := by
  obtain ⟨hl,hu,_⟩ := Numeric.limits
  constructor
  · refine lt_of_le_of_lt (mono (by norm_num)
      (show 3.18 - 0.005 ≤ √10.125 from le_sqrt_of_sq_le (by norm_num))) ?_
    rw [integralThree _ (by norm_num)]
    linarith
  · refine lt_of_lt_of_le ?_ (mono (sqrt_nonneg 10.135)
      (show √10.135 ≤ 3.18 + 0.005 from (sqrt_le_left (by norm_num)).mpr (by norm_num)))
    rw [integralThree _ (by norm_num)]
    linarith

theorem endpoints : bracket (pdf 1) 12.71 ∧ bracket (pdf 3) 3.18 := ⟨one,three⟩

private lemma symmetric (b : ℝ) : (∫ x in (-b)..b, pdf 3 x) = 2 * G b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivativeThree t)
    (continuousThree.intervalIntegrable _ _)]
  simp only [G, neg_div, arctan_neg, neg_sq]
  ring

private lemma narrowStrip (a b : ℝ) (ha : 3 ≤ a) (hab : a ≤ b) :
    2 * G b - 2 * G a ≤ 0.1 * (b-a) := by
  have bound : ∀ t ∈ Set.Ico a b, ‖pdf 3 t‖ ≤ 0.05 := by
    intro t ht
    have h : 3 ≤ t := ha.trans ht.1
    have hp : (3:ℝ) ≤ π * √3 := by
      simpa using mul_le_mul (by linarith [pi_gt_d6] : (3:ℝ) ≤ π)
        (le_sqrt_of_sq_le (by norm_num : (1:ℝ)^2 ≤ 3)) (by norm_num) pi_pos.le
    have hs : (4:ℝ) ≤ 1 + t^2/3 := by nlinarith
    rw [densityThree,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    calc
      (2:ℝ) ≤ 0.05 * 4^2 * 3 := by norm_num
      _ ≤ _ := by gcongr
  have e := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (derivativeThree t).hasDerivWithinAt) bound b (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs] at e
  linarith [le_abs_self (G b - G a)]

theorem printed :
    (0.949 < (∫ x in (-12.71 : ℝ)..12.71, pdf 1 x) ∧
      (∫ x in (-12.71 : ℝ)..12.71, pdf 1 x) < 0.951) ∧
    (0.949 < (∫ x in (-3.18 : ℝ)..3.18, pdf 3 x) ∧
      (∫ x in (-3.18 : ℝ)..3.18, pdf 3 x) < 0.951) := by
  constructor
  · rw [integralOne _ (by norm_num), lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
    obtain ⟨hl,hu⟩ := angles 12.71⁻¹ (by norm_num)
    constructor <;> linarith [pi_lt_d6,pi_gt_d6]
  · have e := three
    rw [bracket,symmetric,symmetric] at e
    rw [symmetric]
    constructor
    · linarith [narrowStrip 3.18 (3.18+0.005) (by norm_num) (by norm_num)]
    · linarith [narrowStrip (3.18-0.005) 3.18 (by norm_num) (by norm_num)]

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Odd
