import Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Shared
import Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Defect
import Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Powers

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Money
open Real Filter Topology Shared
noncomputable section

lemma rLimit : Tendsto r (𝓝[≠] 0) (𝓝 1) := by
  rw [← r0]
  exact (show Continuous r by unfold r d; fun_prop).continuousWithinAt

lemma sLimit : Tendsto s (𝓝[≠] 0) (𝓝 (-5)) := by
  rw [← s0]
  exact (show Continuous s by unfold s d; fun_prop).continuousWithinAt

lemma gap : Tendsto (fun h => (exp h - r h)/h^4) (𝓝[≠] 0) (𝓝 (1/36)) := by
  have u := (Real.continuous_exp.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.sub sLimit
  have h := Defect.defect.div u (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [u.eventually_ne (by norm_num : exp 0 - -5 ≠ 0),self_mem_nhdsWithin] with x hx hn
  simp only [Pi.div_apply,factor]
  change exp x - s x ≠ 0 at hx
  have : x ≠ 0 := hn
  field_simp

lemma coeff : Tendsto (fun h => (exp h - r h)/((s h - r h)*h^4)) (𝓝[≠] 0) (𝓝 (-(1/216))) := by
  have h := gap.div (sLimit.sub rLimit) (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards with x
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv]
  ring

lemma small (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => (a n)^n / (step n ^ 4 * (5:ℝ)^n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (tendsto_pow_const_mul_const_pow_of_lt_one 4 (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num))
  filter_upwards [ha.abs.eventually (gt_mem_nhds (by norm_num : |(1:ℝ)| < 2))] with n hn
  change |a n| < 2 at hn
  rw [abs_div,abs_pow,abs_of_nonneg (by unfold step; positivity : 0 ≤ step n ^ 4 * (5:ℝ)^n)]
  refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hn.le n)
    (by unfold step; positivity)) ?_
  dsimp only [step]
  rw [one_div,inv_pow,div_pow,div_eq_mul_inv,mul_inv,inv_inv]
  exact le_of_eq (by ring)

lemma mesh : Tendsto step atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  show step n ≠ 0
  unfold step
  positivity

def A (n : ℕ) := (1-weight (step n)) * (r (step n)^n / (step n ^ 4 * (5:ℝ)^n)) -
    exp 1 * ((1:ℝ)^n / (step n ^ 4 * (5:ℝ)^n))
def B (n : ℕ) := weight (step n) * s (step n)^n / (step n ^ 4 * (5:ℝ)^n)

lemma la : Tendsto A atTop (𝓝 0) := by
  have w := ((Real.continuous_exp.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.sub
    rLimit).div (sLimit.sub rLimit) (by norm_num)
  norm_num at w
  have h := ((tendsto_const_nhds (x := (1:ℝ)) |>.sub (w.comp mesh)).mul
    (small _ (rLimit.comp mesh))).sub ((tendsto_const_nhds (x := exp 1)).mul
      (small (fun _ => 1) tendsto_const_nhds))
  rw [mul_zero,mul_zero,sub_zero] at h
  exact h

lemma lb : Tendsto (fun n => |B n|) atTop (𝓝 (exp (-3/5)/216)) := by
  have h := (coeff.comp mesh).abs.mul (Powers.growth s slope)
  rw [show |-(1/216:ℝ)| * exp (-3/5) = exp (-3/5)/216 by norm_num; ring] at h
  apply h.congr'
  filter_upwards with n
  simp only [B,weight,Function.comp_apply,step,abs_div,abs_mul,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ) < 5)]
  ring

def calculate (h : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => exp h
  | k+2 => (4*h-4)*calculate h (k+1) + (5+2*h)*calculate h k

theorem certificate :
    (∀ h : ℝ, 0 < h → 0 < r h ∧ s h < 0 ∧
      ∀ x : ℝ, x^2 + (4-4*h)*x - (5+2*h) = 0 ↔ x = r h ∨ x = s h) ∧
    Tendsto (fun h : ℝ => (s h + 5)/h) (𝓝[≠] 0) (𝓝 3) ∧
    Tendsto (fun h => (exp h - r h)/h^4) (𝓝[≠] 0) (𝓝 (1/36)) ∧
    Tendsto (fun h => (exp h - r h)/((s h - r h)*h^4)) (𝓝[≠] 0) (𝓝 (-(1/216))) ∧
    (∀ h, Rule h (calculate h)) ∧
    ∀ z : ℕ → ℕ → ℝ, (∀ n, 1 ≤ n → Rule (step n) (z n)) →
      Tendsto (fun n => |z n n - exp 1| / (step n ^ 4 * (5:ℝ)^n)) atTop
        (𝓝 (exp (-3/5)/216)) := by
  refine ⟨fun _ => roots,slope,gap,coeff,fun h => by simp [Rule,calculate],?_⟩
  intro z hz
  have l := lb.sub la.abs
  have u := lb.add la.abs
  rw [abs_zero,sub_zero] at l
  rw [abs_zero,add_zero] at u
  have t : Tendsto (fun n => |A n + B n|) atTop (𝓝 (exp (-3/5)/216)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le l u (fun n => ?_) (fun n => ?_)
    · have h := abs_add_le (A n + B n) (-A n)
      rw [show A n + B n + -A n = B n by ring,abs_neg] at h
      exact sub_le_iff_le_add.mpr h
    · exact (abs_add_le _ _).trans_eq (add_comm _ _)
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he : A n + B n = (z n n - exp 1)/(step n ^ 4 * (5:ℝ)^n) := by
    rw [representation (hz n hn)]
    unfold A B
    rw [one_pow]
    ring
  rw [he,abs_div,abs_of_pos (by unfold step; positivity : 0 < step n ^ 4 * (5:ℝ)^n)]
end
end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Money
