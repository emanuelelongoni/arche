import Arche.Developments.WanderingCentre.Basic
import Arche.Lessons.SecondProofs.AbsolutelyMonotone

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.ana.deriv.taylor.wandering-centre`, stated in the exercise
"Why the signs are enough".

The substitution in the integral (`scaled`), the growth of the derivatives (`AbsMono.mono`) and the
step to the left of the centre (`stepThree`) come from the certificate of the atom
`ana.second-proofs.bernstein`.
-/

namespace Arche.Developments.WanderingCentre.Claim7

open Filter Topology Set Nat
open Arche.Lessons.SecondProofs.AbsolutelyMonotone
open scoped ContDiff

/-- The claim `m7`. -/
theorem certificate (f : ℝ → ℝ) (a b c : ℝ)
    -- `f` has derivatives of all orders between `a` and `b`, and none is negative at any point
    (smooth : ContDiffOn ℝ ∞ f (Ioo a b)) (signs : ∀ n : ℕ, ∀ x ∈ Ioo a b, 0 ≤ iteratedDeriv n f x)
    (hc : c ∈ Ioo a b) :
    -- `R n x` is the error of the Taylor polynomial `T_n` with the centre `c`
    let R : ℕ → ℝ → ℝ := fun n x => f x - taylorPoly f n c x
    (∀ x y, c < x → x < y → y < b →
      -- 1. the error lies between 0 and the function
      (∀ n, 0 ≤ R n y ∧ R n y ≤ f y) ∧
      -- 2. the error divided by the power is an integral, and it does not get smaller
      (∀ n, R n x / (x - c) ^ (n + 1) =
        ∫ u in (0 : ℝ)..1, (1 - u) ^ n / n ! * iteratedDeriv (n + 1) f (c + u * (x - c))) ∧
      (∀ n, R n x / (x - c) ^ (n + 1) ≤ R n y / (y - c) ^ (n + 1)) ∧
      -- 3. so the error at `x` is a small part of the function at `y`, and goes to 0
      (∀ n, R n x ≤ ((x - c) / (y - c)) ^ (n + 1) * f y) ∧
      Tendsto (fun n => R n x) atTop (𝓝 0)) ∧
    -- to the left of the centre the errors go to 0, too
    (∀ x, a < x → x < c → c - x < b - c → Tendsto (fun n => R n x) atTop (𝓝 0)) := by
  have h : AbsMono f a b := ⟨smooth, signs⟩
  intro R
  have same (n : ℕ) (x : ℝ) :
      R n x = Arche.Lessons.SecondProofs.AbsolutelyMonotone.R f c n x := rfl
  have quotient (n : ℕ) (x : ℝ) (cx : c < x) (xb : x < b) : R n x / (x - c) ^ (n + 1) =
      ∫ u in (0 : ℝ)..1, (1 - u) ^ n / n ! * iteratedDeriv (n + 1) f (c + u * (x - c)) := by
    have p : (x - c) ^ (n + 1) ≠ 0 := pow_ne_zero _ (sub_pos.mpr cx).ne'
    rw [same, scaled h hc ⟨hc.1.trans cx, xb⟩ n, mul_div_cancel_left₀ _ p]
    simp only [mul_comm (x - c)]
  have place {x : ℝ} (hx : x ∈ Ioo a b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      c + u * (x - c) ∈ Ioo a b := by
    rw [mul_comm]
    exact inside hc hx hu
  have int (n : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) : IntervalIntegrable
      (fun u => (1 - u) ^ n / n ! * iteratedDeriv (n + 1) f (c + u * (x - c)))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact (by fun_prop : Continuous fun u : ℝ => (1 - u) ^ n / n !).continuousOn.mul
      ((h.cont (n + 1)).comp (by fun_prop) fun u hu => place hx hu)
  refine ⟨fun x y cx xy yb => ?_, fun x ax xc near => stepThree h hc ax xc near⟩
  have xm : x ∈ Ioo a b := ⟨hc.1.trans cx, xy.trans yb⟩
  have ym : y ∈ Ioo a b := ⟨xm.1.trans xy, yb⟩
  have cy : c < y := cx.trans xy
  refine ⟨fun n => ⟨(right_bounds h hc cy le_rfl yb n).1, ?_⟩, fun n => quotient n x cx xm.2,
    fun n => ?_, fun n => (right_bounds h hc cx xy.le yb n).2, stepOne h hc cx xm.2⟩
  · -- all terms of the polynomial are not negative
    have : 0 ≤ taylorPoly f n c y := P_nonneg h hc cy.le n
    simp only [R]
    linarith
  · -- the derivative of the order `n + 1` never falls
    rw [quotient n x cx xm.2, quotient n y cy yb]
    refine intervalIntegral.integral_mono_on zero_le_one (int n xm) (int n ym) fun u hu => ?_
    refine mul_le_mul_of_nonneg_left (h.mono (n + 1) (place xm hu) (place ym hu) ?_)
      (div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) n) (by positivity))
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right xy.le c) hu.1
    linarith

end Arche.Developments.WanderingCentre.Claim7
