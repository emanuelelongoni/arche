import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles2.Rounding

open Complex
noncomputable section

def t : ℂ := (Real.sqrt 2 : ℂ) * I
def pt (x y : ℤ) : ℂ := x + y * t
def a := pt 7 5
def b := pt 3 1
def q := pt 3 1
def r := pt 0 (-1)

lemma tsq : t^2 = -2 := by
  rw [t,mul_pow,I_sq,← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma sq (x y : ℤ) : ‖pt x y‖^2 = ((x^2 + 2*y^2 : ℤ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [pt,t,Complex.normSq_apply]
  linear_combination (y : ℝ)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

lemma exact_division : a / b = (31 + 8*t)/11 := by
  have hn : b ≠ 0 := by
    intro h
    have e := sq 3 1
    rw [show pt 3 1 = 0 from h] at e
    norm_num at e
  rw [div_eq_iff hn]
  norm_num [a,b,pt]
  linear_combination -8/11 * tsq

lemma distance (x y : ℤ) :
    ‖a/b - pt x y‖^2 * 121 = (((31-11*x)^2 + 2*(8-11*y)^2 : ℤ) : ℝ) := by
  have h : (a/b - pt x y) * 11 = pt (31-11*x) (8-11*y) := by
    rw [exact_division]
    simp [pt]
    ring
  rw [← sq,← h,norm_mul,mul_pow]
  norm_num

lemma nearest (x y : ℤ) :
    ‖a/b - pt x y‖ ≤ ‖a/b - q‖ ↔ x = 3 ∧ y = 1 := by
  constructor
  · intro h
    have he := distance 3 1
    norm_num at he
    unfold q at h
    have hl : (((31-11*x)^2 + 2*(8-11*y)^2 : ℤ) : ℝ) ≤ 22 := by
      rw [← distance]
      nlinarith [norm_nonneg (a/b - pt x y)]
    have hk : (31-11*x)^2 + 2*(8-11*y)^2 ≤ 22 := by exact_mod_cast hl
    have hd : ∀ z : ℤ, z^2 ≤ 22 → -4 ≤ z ∧ z ≤ 4 := by
      intro z hz
      constructor <;> by_contra! hh <;> nlinarith
    have h1 := hd (31-11*x) (by nlinarith [sq_nonneg (8-11*y)])
    have h2 := hd (8-11*y) (by nlinarith [sq_nonneg (31-11*x)])
    omega
  · rintro ⟨rfl,rfl⟩
    exact le_rfl

theorem certificate :
    a / b = (31 + 8*t)/11 ∧
    (∀ x y : ℤ, ‖a/b - pt x y‖ ≤ ‖a/b - q‖ ↔ x = 3 ∧ y = 1) ∧
    q*b = pt 7 6 ∧ a = q*b+r ∧ r = -t ∧ ‖r‖^2 = 2 ∧ ‖b‖^2 = 11 ∧ ‖r‖ < ‖b‖ := by
  have h : q*b = pt 7 6 := by
    norm_num [q,b,pt]
    linear_combination tsq
  have hr : ‖r‖^2 = 2 := by rw [r,sq]; norm_num
  have hb : ‖b‖^2 = 11 := by rw [b,sq]; norm_num
  refine ⟨exact_division,nearest,h,?_,?_,hr,hb,?_⟩
  · rw [h]
    norm_num [a,r,pt]
    ring
  · simp [r,pt]
  · nlinarith [norm_nonneg b]

end
end Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles2.Rounding
