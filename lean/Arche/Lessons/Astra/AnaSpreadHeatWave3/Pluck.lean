import Mathlib

namespace Arche.Lessons.Astra.AnaSpreadHeatWave3.Pluck

open Real intervalIntegral Set
noncomputable section

def triangle (a x : ℝ) := if x ≤ a then x / a else (1-x)/(1-a)

def b (a : ℝ) (n : ℕ) := 2 * ∫ x in (0:ℝ)..1, triangle a x * sin (n * π * x)

private lemma part (l r k m : ℝ) (hk : k ≠ 0) (f : ℝ → ℝ)
    (d : ∀ x, HasDerivAt f m x) :
    (∫ x in l..r, f x * sin (k*x)) =
      f r * (-cos (k*r)/k) - f l * (-cos (k*l)/k) +
        m * (sin (k*r) - sin (k*l))/k^2 := by
  have e (x : ℝ) : HasDerivAt (fun y => -cos (k*y)/k) (sin (k*x)) x := by
    convert (((hasDerivAt_id' x).const_mul k).cos.neg.div_const k) using 1
    field_simp
  have g (x : ℝ) : HasDerivAt (fun y => -m * sin (k*y)/k^2) (m * (-cos (k*x)/k)) x := by
    convert ((((hasDerivAt_id' x).const_mul k).sin.const_mul (-m)).div_const (k^2)) using 1
    field_simp
  rw [integral_mul_deriv_eq_deriv_mul (u' := fun _ => m) (v := fun x => -cos (k*x)/k)
    (v' := fun x => sin (k*x)) (fun x _ => d x) (fun x _ => e x)
    (continuous_const.intervalIntegrable l r) (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => g x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem formula {a : ℝ} (ha : 0 < a) (hb : a < 1) {n : ℕ} (hn : 0 < n) :
    b a n = 2 * Real.sin (n * Real.pi * a) / ((n:ℝ)^2 * Real.pi^2 * a * (1-a)) := by
  have hc : 0 < 1-a := sub_pos.mpr hb
  have same : a/a = (1-a)/(1-a) := by rw [div_self ha.ne',div_self hc.ne']
  have ct : Continuous (triangle a) := by
    unfold triangle
    exact continuous_if_le continuous_id' continuous_const (by fun_prop) (by fun_prop)
      (fun _ h => by rw [h]; exact same)
  let k := n * π
  have hk : k ≠ 0 := by unfold k; positivity
  have cont : Continuous (fun x => triangle a x * sin (k*x)) := by fun_prop
  have left : (∫ x in (0:ℝ)..a, triangle a x * sin (k*x)) =
      ∫ x in (0:ℝ)..a, (x/a) * sin (k*x) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le ha.le] at hx
    simp [triangle,hx.2]
  have right : (∫ x in a..1, triangle a x * sin (k*x)) =
      ∫ x in a..1, ((1-x)/(1-a)) * sin (k*x) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le hb.le] at hx
    rcases hx.1.eq_or_lt with rfl | h
    · simp [triangle,same]
    · simp [triangle,not_le.mpr h]
  unfold b
  rw [← integral_add_adjacent_intervals (cont.intervalIntegrable 0 a) (cont.intervalIntegrable a 1),
    left,right, part 0 a k (1/a) hk (fun x => x/a) (fun x => (hasDerivAt_id' x).div_const a),
    part a 1 k (-1/(1-a)) hk (fun x => (1-x)/(1-a))
      (fun x => ((hasDerivAt_id' x).const_sub 1).div_const (1-a))]
  simp only [div_self ha.ne',div_self hc.ne',mul_zero,sub_self,mul_one,zero_div,zero_mul,
    one_mul,sin_zero,k,sin_nat_mul_pi]
  field_simp
  ring

end
end Arche.Lessons.Astra.AnaSpreadHeatWave3.Pluck
