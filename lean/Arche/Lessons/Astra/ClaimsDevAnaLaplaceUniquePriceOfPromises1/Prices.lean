import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Prices
open Set MeasureTheory Real
noncomputable section

def price (p : ℝ) (f : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), exp (-p*t) * f t

lemma plain {p : ℝ} (hp : 0 < p) :
    (∫ t in Ioi (0:ℝ), exp (-p*t)) = 1/p := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hp)]
  simp

theorem basic (p : ℝ) (hp : 0 < p) :
    (∫ t in Ioi (0:ℝ), exp (-p*t)) = 1/p ∧
    (∫ t in Ioi (0:ℝ), t * exp (-p*t)) = 1/p^2 ∧
    (∀ b : ℝ, 0 ≤ b → price p (fun t => exp (-b*t)) = 1/(p+b)) ∧
    (1/p = 1/(20*p^2) ↔ p = 1/20) := by
  refine ⟨plain hp,?_,?_,?_⟩
  · have e := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hp
    have g : Gamma 2 = 1 := by simp
    norm_num [g, div_pow, neg_mul] at e ⊢
    exact e
  · intro b hb
    have e (t : ℝ) : exp (-p*t)*exp (-b*t) = exp (-(p+b)*t) := by
      rw [← exp_add]; congr 1; ring
    simp only [price, e]
    exact plain (by linarith)
  · constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      rw [h]; norm_num

def stream (a b c t : ℝ) := a + b*exp (-t) + c*exp (-2*t)

lemma evaluation (a b c p : ℝ) (hp : 0 < p) :
    price p (stream a b c) = a*(1/p) + b*(1/(p+1)) + c*(1/(p+2)) := by
  have e (t : ℝ) : exp (-p*t) * stream a b c t =
      a*exp (-p*t) + b*exp (-(p+1)*t) + c*exp (-(p+2)*t) := by
    unfold stream
    rw [show -(p+1)*t = -p*t + -t by ring, show -(p+2)*t = -p*t + -2*t by ring,
      exp_add, exp_add]
    ring
  have i (r q : ℝ) (hq : 0 < q) : Integrable (fun t => r*exp (-q*t))
      (volume.restrict (Ioi (0:ℝ))) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul r
  have h1 : 0 < p+1 := by linarith
  have h2 : 0 < p+2 := by linarith
  simp only [price,e]
  have ab : Integrable (fun t => a*exp (-p*t) + b*exp (-(p+1)*t)) (volume.restrict (Ioi (0:ℝ))) := (i a p hp).add (i b _ h1)
  rw [integral_add ab (i c _ h2), integral_add (i a _ hp) (i b _ h1)]
  simp only [integral_const_mul, plain hp, plain h1, plain h2]

theorem two (b c : ℝ) :
    (price 1 (fun t => 1+b*exp (-t)+c*exp (-2*t)) = 0 ∧
     price 2 (fun t => 1+b*exp (-t)+c*exp (-2*t)) = 0) ↔ b = -6 ∧ c = 6 := by
  change (price 1 (stream 1 b c) = 0 ∧ price 2 (stream 1 b c) = 0) ↔ _
  rw [evaluation _ _ _ _ (by norm_num), evaluation _ _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h,k⟩
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    norm_num

def x (t : ℝ) := exp (-t) + 2 * exp (-2*t)

theorem ode :
    x 0 = 3 ∧ (∀ t, HasDerivAt x (exp (-t) - 2*x t) t) ∧
    ∀ p : ℝ, 0 < p → price p x = 3/(p+2) + 1/((p+1)*(p+2)) := by
  refine ⟨by norm_num [x],?_,?_⟩
  · intro t
    have d := (hasDerivAt_id' t).neg.exp.add
      ((((hasDerivAt_id' t).const_mul (-2)).exp).const_mul 2)
    convert! d using 1
    simp [x]
    ring
  · intro p hp
    rw [show x = stream 0 1 2 by funext t; simp [x,stream], evaluation _ _ _ _ hp]
    field_simp
    ring

end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Prices

