import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Numeric
open Real

def p (x : ℝ) := 1 - 2 / π * (arctan (√(x/3)) + √(x/3) / (1+x/3))
def q (x : ℝ) := ((1+x/3)⁻¹)^3

private lemma bound (x a b c d l r : ℝ)
    (hx : 0 < x) (ha : 0 < a) (hc : 0 < c)
    (ha' : a^2 ≤ x/3) (hb : x/3 ≤ b^2) (hb' : 0 < b)
    (hl : c * (1 + b*1.732051) ≤ a - 1.732051)
    (hr : b - 1.732050 ≤ d * (1 + a*1.732050)) (hd : 0 < d)
    (ll : 2 * (d + b/(1+x/3)) < (1/3 - l) * 3.141592)
    (rr : (1/3 - r) * 3.141593 < 2 * (c/1.00033 + a/(1+x/3)))
    (rl : l < 1/3) (ru : r < 1/3) (small : 1 + d^2 ≤ 1.00033^2) :
    l < p x ∧ p x < r := by
  let t := √(x/3)
  let z := (t - √3) / (1 + t*√3)
  have ht : a ≤ t := le_sqrt_of_sq_le ha'
  have ht' : t ≤ b := (sqrt_le_left hb'.le).mpr hb
  have g : 1.732050 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
  have g' : √3 ≤ 1.732051 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have cz : c ≤ z := by
    apply (le_div_iff₀ (by positivity : 0 < 1 + t*√3)).mpr
    calc
      _ ≤ c * (1 + b*1.732051) := by gcongr
      _ ≤ _ := hl.trans (by linarith)
  have dz : z ≤ d := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + t*√3)).mpr
    calc
      _ ≤ b - 1.732050 := by linarith
      _ ≤ _ := hr.trans (by gcongr)
  have zp := hc.trans_le cz
  have zup : √(1+z^2) ≤ 1.00033 := by
    apply (sqrt_le_left (by norm_num)).mpr
    exact le_trans (by gcongr) small
  have low : c / 1.00033 ≤ arctan z := by
    have e := sin_le (arctan_nonneg.mpr zp.le)
    rw [sin_arctan] at e
    exact le_trans (by gcongr) e
  have high := (arctan_le_self zp.le).trans dz
  have add : arctan t - π/3 = arctan z := by
    have e := arctan_add (x := t) (y := -√3) (by nlinarith [mul_nonneg (ha.le.trans ht) (sqrt_nonneg 3)])
    rw [arctan_neg, arctan_sqrt_three, mul_neg, sub_neg_eq_add] at e
    exact e
  have h1 := mul_le_mul_of_nonneg_left pi_gt_d6.le (sub_nonneg.mpr rl.le)
  have h2 := mul_le_mul_of_nonneg_left pi_lt_d6.le (sub_nonneg.mpr ru.le)
  have u := div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 1+x/3)
  have v := div_le_div_of_nonneg_right ht' (by positivity : 0 ≤ 1+x/3)
  change l < 1 - 2 / π * (arctan t + t / (1+x/3)) ∧
    1 - 2 / π * (arctan t + t / (1+x/3)) < r
  rw [div_mul_eq_mul_div,lt_sub_comm,sub_lt_comm,div_lt_iff₀ pi_pos,lt_div_iff₀ pi_pos]
  constructor <;> linarith

theorem limits :
    0.05 < p 10.125 ∧ p 10.135 < 0.05 ∧
    0.0499 < p 10.13 ∧ p 10.13 < 0.05 ∧
    0.05 < q 5.135 ∧ q 5.145 < 0.05 ∧ 0.05 < q 5.14 ∧ q 5.14 < 0.0501 := by
  have a := bound 10.125 1.837117 1.837118 0.025122 0.025125 0.05 0.051
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b := bound 10.135 1.838024 1.838025 0.025330 0.025332 0.049 0.05
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have c := bound 10.13 1.837570 1.837571 0.025226 0.025229 0.0499 0.05
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨a.1,b.2,c.1,c.2,by norm_num [q]⟩

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Numeric
