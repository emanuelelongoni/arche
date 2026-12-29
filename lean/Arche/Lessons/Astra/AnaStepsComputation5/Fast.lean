import Mathlib

namespace Arche.Lessons.Astra.AnaStepsComputation5.Fast
open Real Set
noncomputable section

def a : ℝ := 10^6/(10^6+1)
def b : ℝ := 1000/(10^6+1)
def slow (t : ℝ) := a*cos t + b*sin t
def solution (t : ℝ) := slow t - a*exp (-1000*t)
def field (t y : ℝ) := -1000*(y-cos t)
def explicitStep (h t y : ℝ) := y + h * field t y
def implicitStep (h t y : ℝ) := (y + 1000*h*cos (t+h))/(1+1000*h)

lemma initial : solution 0 = 0 := by simp [solution,slow]

lemma ode (t : ℝ) : HasDerivAt solution (field t (solution t)) t := by
  have d := (((hasDerivAt_cos t).const_mul a).add ((hasDerivAt_sin t).const_mul b)).sub
    (((((hasDerivAt_id' t).const_mul (-1000)).exp)).const_mul a)
  convert d using 1 <;> try rfl
  simp only [solution,field,slow,a,b]
  ring

lemma deviation (z : ℝ → ℝ)
    (hz : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt z (field t (z t)) (Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) : z t - solution t = z 0 * exp (-1000*t) := by
  let F (u : ℝ) := (z u - solution u) * exp (1000*u)
  have d (u : ℝ) (hu : u ∈ Ici (0:ℝ)) : HasDerivWithinAt F 0 (Ici 0) u := by
    convert ((hz u hu).sub (ode u).hasDerivWithinAt).mul
      (((hasDerivAt_id' u).const_mul 1000).exp.hasDerivWithinAt) using 1
    simp only [field,Pi.sub_apply]
    ring
  have c := (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := F) (fun u hu => (d u hu).differentiableWithinAt)
    (fun u hu => by
      rw [(d u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ _ hu)]
      simp) (show t ∈ Ici 0 from ht) (show (0:ℝ) ∈ Ici 0 by simp)
  simp [F,initial] at c
  rw [neg_mul,exp_neg,← div_eq_mul_inv,eq_div_iff (exp_pos _).ne']
  exact c

lemma close (t : ℝ) : |slow t - cos t| < 0.001 := by
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [sq_abs]
  have sum : (1000 * sin t - cos t)^2 + (sin t + 1000 * cos t)^2 = 1000001 := by
    linear_combination 1000001 * Real.sin_sq_add_cos_sq t
  unfold slow a b
  nlinarith only [sum,sq_nonneg (sin t + 1000 * cos t)]

lemma transient (t : ℝ) (ht : 0.01 ≤ t) : |a * exp (-1000*t)| < 0.0001 := by
  have e : 10000 < exp (1000*t) := by
    calc
      (10000:ℝ) < 2.7^(10:ℕ) := by norm_num
      _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 10 := by rw [← exp_natCast_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  rw [neg_mul,exp_neg,← div_eq_mul_inv,abs_of_pos (by unfold a; positivity),
    div_lt_iff₀ (exp_pos _)]
  unfold a
  linarith

theorem certificate :
    solution 0 = 0 ∧ (∀ t, HasDerivAt solution (field t (solution t)) t) ∧
    (∀ z : ℝ → ℝ, (∀ t ∈ Ici (0:ℝ), HasDerivWithinAt z (field t (z t)) (Ici 0) t) →
      (∀ t ≥ 0, z t - solution t = z 0 * exp (-1000*t)) ∧
      (z 0 = 0 → EqOn z solution (Ici 0))) ∧
    (∀ t, |slow t - cos t| < 0.001) ∧
    (∀ t ≥ 0.01, |a * exp (-1000*t)| < 0.0001 ∧ |solution t - cos t| < 0.0011 ∧
      |deriv solution t| < 1.1) ∧
    (∀ h t y z : ℝ, explicitStep h t y - explicitStep h t z = (1-1000*h)*(y-z)) ∧
    (1-1000*(0.01:ℝ) = -9) ∧
    (∀ h : ℝ, |1-1000*h| ≤ 1 ↔ 0 ≤ h ∧ h ≤ 0.002) ∧
    (∀ h : ℝ, 0 < h →
      (∀ t y w, w = y + h * field (t+h) w ↔ w = implicitStep h t y) ∧
      (∀ t y z, implicitStep h t y - implicitStep h t z = 1/(1+1000*h)*(y-z)) ∧
      0 < 1/(1+1000*h) ∧ 1/(1+1000*h) < 1) := by
  refine ⟨initial,ode,?_,close,?_,?_,by norm_num,?_,?_⟩
  · intro z hz
    refine ⟨deviation z hz,fun h0 t ht => sub_eq_zero.mp ?_⟩
    rw [deviation z hz t ht,h0,zero_mul]
  · intro t ht
    have r := transient t ht
    have s : |solution t - cos t| < 0.0011 := by
      unfold solution
      rw [abs_lt]
      constructor <;> linarith [(abs_lt.mp (close t)).1,(abs_lt.mp (close t)).2,
        (abs_lt.mp r).1,(abs_lt.mp r).2]
    refine ⟨r,s,?_⟩
    rw [(ode t).deriv,field,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1000)]
    linarith
  · intros; unfold explicitStep field; ring
  · intro h
    rw [abs_le]
    constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith
  · intro h hh
    have p : 0 < 1 + 1000*h := by positivity
    refine ⟨?_,?_,by positivity,(div_lt_iff₀ p).mpr (by linarith)⟩
    · intro t y w
      rw [implicitStep,eq_div_iff p.ne',field]
      constructor <;> intro he <;> linarith
    · intros; unfold implicitStep; ring

end
end Arche.Lessons.Astra.AnaStepsComputation5.Fast
