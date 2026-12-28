import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz2.Forms

private theorem minimum (A B C : ℝ) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ A - 2*t*C + t^2*B) : C^2 ≤ A*B := by
  rcases hB.eq_or_lt with he | hp
  · subst B
    have hc : C = 0 := by
      by_contra hn
      have lin := h ((A+1)/(2*C))
      rw [mul_zero, add_zero, show 2*((A+1)/(2*C))*C = A+1 by field_simp] at lin
      linarith
    simp [hc]
  · have best : 0 ≤ A - C^2/B := by
      convert h (C/B) using 1
      field_simp
      ring
    exact (div_le_iff₀ hp).mp (sub_nonneg.mp best)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma expansion {P : V → V → ℝ} (bil : IsBilinearMap ℝ P) (a b : V) (t : ℝ) :
    P (a - t • b) (a - t • b) = P a a - t*P a b - t*P b a + t^2*P b b := by
  rw [sub_eq_add_neg, ← neg_smul]
  simp only [bil.add_left, bil.add_right, bil.smul_left, bil.smul_right, smul_eq_mul]
  ring

theorem form (P : V → V → ℝ) (bil : IsBilinearMap ℝ P)
    (sym : ∀ a b, P a b = P b a) (pos : ∀ v, 0 ≤ P v v) (a b : V) :
    P a b ^ 2 ≤ P a a * P b b := by
  apply minimum _ _ _ (pos b)
  intro t
  have h := pos (a - t • b)
  rw [expansion bil, sym b a] at h
  linarith

open intervalIntegral MeasureTheory

theorem integrals (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, f x * g x)^2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  rw [← Set.uIcc_of_le hab] at hf hg
  apply minimum _ _ _ (integral_nonneg hab fun x _ => sq_nonneg _)
  intro t
  have i : IntervalIntegrable (fun x => f x ^ 2) volume a b := (hf.pow 2).intervalIntegrable
  have j : IntervalIntegrable (fun x => 2*t*(f x*g x)) volume a b :=
    (continuousOn_const.mul (hf.mul hg)).intervalIntegrable
  have k : IntervalIntegrable (fun x => t^2*g x^2) volume a b :=
    (continuousOn_const.mul (hg.pow 2)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i j, ← intervalIntegral.integral_add (i.sub j) k]
  apply integral_nonneg hab
  intro x _
  nlinarith [sq_nonneg (f x - t*g x)]

noncomputable def exceptional (x y : ℝ) := if x = y then x^2 else 2*x*y
def twisted (a b : ℝ × ℝ) := a.1*b.1 + a.2*b.2 + 2*(a.1*b.2 - a.2*b.1)
def indefinite (a b : ℝ × ℝ) := a.1*b.1 - a.2*b.2

theorem bench :
    ((∀ x y, exceptional x y = exceptional y x) ∧ (∀ x, 0 ≤ exceptional x x) ∧
      ¬ IsBilinearMap ℝ exceptional ∧
      exceptional (1-2) (1-2) ≠ exceptional 1 1 - exceptional 1 2 - exceptional 2 1 + exceptional 2 2 ∧
      exceptional 1 1 * exceptional 2 2 < exceptional 1 2 ^ 2) ∧
    (IsBilinearMap ℝ twisted ∧ (∀ a, 0 ≤ twisted a a) ∧
      twisted (1,0) (0,1) ≠ twisted (0,1) (1,0) ∧
      twisted (1,-1) (1,-1) ≠ twisted (1,0) (1,0) - 2*twisted (1,0) (0,1) + twisted (0,1) (0,1) ∧
      twisted (1,0) (1,0) * twisted (0,1) (0,1) < twisted (1,0) (0,1) ^ 2) ∧
    (IsBilinearMap ℝ indefinite ∧ (∀ a b, indefinite a b = indefinite b a) ∧
      indefinite (0,1) (0,1) < 0 ∧
      indefinite (1,0) (1,0) - 2*(1/2)*indefinite (1,0) (5,4) + (1/2)^2*indefinite (5,4) (5,4) < 0 ∧
      indefinite (1,0) (1,0) * indefinite (5,4) (5,4) < indefinite (1,0) (5,4) ^ 2) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩
  · intro x y
    by_cases h : x = y
    · rw [h]
    · simp [exceptional, h, Ne.symm h]; ring
  · intro x
    simpa [exceptional] using sq_nonneg x
  · intro bil
    have h := bil.smul_right 2 1 1
    norm_num [exceptional] at h
  · norm_num [exceptional]
  · norm_num [exceptional]
  · constructor <;> intros <;> simp [twisted] <;> ring
  · intro a
    unfold twisted
    nlinarith [sq_nonneg a.1, sq_nonneg a.2]
  · norm_num [twisted]
  · norm_num [twisted]
  · norm_num [twisted]
  · constructor <;> intros <;> simp [indefinite] <;> ring
  · intros; unfold indefinite; ring
  · norm_num [indefinite]
  · norm_num [indefinite]

  · norm_num [indefinite]

end Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz2.Forms
