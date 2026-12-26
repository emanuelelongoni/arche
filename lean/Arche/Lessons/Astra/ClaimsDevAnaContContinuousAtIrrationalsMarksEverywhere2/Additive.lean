import Arche.Lessons.ContinuousFunctions.Additive

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere2.Additive

open Arche.Lessons.ContinuousFunctions.Additive

private theorem scale {f : ℝ → ℝ} (h : ∀ x y, f (x+y) = f x + f y) (r : ℚ) (x : ℝ) :
    f ((r : ℝ)*x) = r*f x := by
  let F : ℝ →+ ℝ := ⟨⟨f, by simpa using h 0 0⟩, h⟩
  change F ((r : ℝ)*x) = r*F x
  simpa only [Rat.smul_def] using map_rat_smul F r x

theorem wild_prices :
    (∃ f : ℝ → ℝ, (∀ x y, f (x+y) = f x + f y) ∧ f 1 = 1 ∧ f (√2) = 0) ∧
    ∀ f : ℝ → ℝ, (∀ x y, f (x+y) = f x + f y) → f 1 = 1 → f (√2) = 0 →
      (∀ r s : ℚ, f ((r : ℝ) + s*√2) = r) ∧
      f (3 + 2*√2) = 3 ∧ f (1/√2) = 0 ∧ f (1/(√2-1)) = 1 := by
  obtain ⟨g, hg, g1, g2, _⟩ := wild
  refine ⟨⟨g,hg,g1,g2⟩, ?_⟩
  intro f h h1 h2
  have values (r s : ℚ) : f ((r : ℝ) + s*√2) = r := by
    have hr : f (r : ℝ) = r := by simpa [h1] using scale h r 1
    rw [h, hr, scale h, h2, mul_zero, add_zero]
  have sq : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (1:ℝ)/√2 = 1/2*√2 := by
    rw [div_eq_iff (by positivity)]
    linear_combination -sq/2
  have d : (1:ℝ)/(√2-1) = 1+√2 := by
    rw [div_eq_iff (by nlinarith [Real.sqrt_nonneg 2])]
    linear_combination -sq
  refine ⟨values, ?_, ?_, ?_⟩
  · simpa using values 3 2
  · rw [e]; simpa using values 0 (1/2)
  · rw [d]; simpa using values 1 1

def conclusion (f : ℝ → ℝ) :=
  (∀ x, f x = x*f 1) ∧ (∀ x, oscillation f x = 0) ∧
  ∃ M : ℝ, ∀ x y : ℝ, |x| < 1 → |y| < 1 → |f x - f y| ≤ M

private theorem finish {f : ℝ → ℝ} (h : ∀ x, f x = f 1 * x) : conclusion f := by
  have hc : Continuous f := (funext h).symm ▸ (show Continuous (fun x => f 1*x) by fun_prop)
  refine ⟨fun x => (h x).trans (mul_comm _ _),
    fun x => (hc.continuousAt (x := x)).oscillation_eq_zero, 2*|f 1|, ?_⟩
  intro x y hx hy
  rw [h x, h y, ← mul_sub, abs_mul, mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)

theorem which_force_multiplication :
    (∀ f : ℝ → ℝ, (∀ x y, f (x+y) = f x + f y) →
      (ContinuousAt f 100 → conclusion f) ∧
      ((∀ x : ℝ, 3 < x → x < 4 → 0 ≤ f x) → conclusion f) ∧
      (∀ r : ℚ, f r = (r : ℝ)*f 1) ∧
      ((∀ x : ℝ, |x| < 1/1000 → |f x| ≤ 1) → conclusion f)) ∧
    ∃ f : ℝ → ℝ, (∀ x y, f (x+y) = f x + f y) ∧
      (∀ r : ℚ, f r = (r : ℝ)*f 1) ∧ ¬ ∀ x, f x = x*f 1 := by
  have rat (f : ℝ → ℝ) (h : ∀ x y, f (x+y) = f x + f y) (r : ℚ) :
      f r = (r : ℝ)*f 1 := by simpa using scale h r 1
  constructor
  · intro f h
    refine ⟨fun c => finish (linear h (Or.inl ⟨100,c⟩)), ?_, rat f h, ?_⟩
    · intro nonneg
      have neg : ∀ x y, -f (x+y) = -f x + -f y := by intros; rw [h]; ring
      have upper : BoundedAboveOnInterval (fun x => -f x) :=
        ⟨13/4,15/4,0,by norm_num,fun x hx =>
          neg_nonpos.mpr (nonneg x (by linarith [hx.1]) (by linarith [hx.2]))⟩
      have H := linear (f := fun x => -f x) neg (Or.inr (Or.inr (Or.inr upper)))
      exact finish (fun x => by simpa using H x)
    · intro bounded
      apply finish
      apply linear h
      right; right; right
      refine ⟨0,1/2000,1,by norm_num,fun x hx => (le_abs_self _).trans (bounded x ?_)⟩
      rw [abs_of_nonneg hx.1]
      linarith [hx.2]
  · obtain ⟨f, h, _, _, nonlinear, _⟩ := wild
    exact ⟨f,h,rat f h,fun e => nonlinear ⟨f 1, fun x => (e x).trans (mul_comm _ _)⟩⟩

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere2.Additive
