import Mathlib

open Real

namespace Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing1.Tyre

noncomputable section

def X (R a u v : ℝ) : ℝ × ℝ × ℝ :=
  ((R+a*cos (2*π*v))*cos (2*π*u), (R+a*cos (2*π*v))*sin (2*π*u), a*sin (2*π*v))

def speed (R a v u : ℝ) : ℝ :=
  sqrt ((deriv (fun t => (X R a t v).1) u)^2 +
    (deriv (fun t => (X R a t v).2.1) u)^2 + (deriv (fun t => (X R a t v).2.2) u)^2)

def length (R a v : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, speed R a v u

private theorem length_eq (R a v : ℝ) (h : 0 ≤ R+a*cos (2*π*v)) :
    length R a v = 2*π*(R+a*cos (2*π*v)) := by
  have hs (u : ℝ) : speed R a v u = 2*π*(R+a*cos (2*π*v)) := by
    have hu : HasDerivAt (fun t : ℝ => 2*π*t) (2*π) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (2*π)
    have h₁ := (hu.cos.const_mul (R+a*cos (2*π*v))).deriv
    have h₂ := (hu.sin.const_mul (R+a*cos (2*π*v))).deriv
    unfold speed X
    rw [h₁, h₂, deriv_const]
    rw [show
      ((R+a*cos (2*π*v))*(-sin (2*π*u)*(2*π)))^2 +
        ((R+a*cos (2*π*v))*(cos (2*π*u)*(2*π)))^2 + 0^2 =
      (2*π*(R+a*cos (2*π*v)))^2 * (sin (2*π*u)^2 + cos (2*π*u)^2) by ring]
    rw [sin_sq_add_cos_sq, mul_one, sqrt_sq (by positivity)]
  simp [length, hs]

private theorem closed (R a v : ℝ) : X R a 1 v = X R a 0 v := by
  simp [X]

theorem tyre_lengths (R a : ℝ) (ha : 0 < a) (hR : a < R) :
    X R a 1 0 = X R a 0 0 ∧ X R a 1 (1/2) = X R a 0 (1/2) ∧
    length R a 0 = 2*π*(R+a) ∧ length R a (1/2) = 2*π*(R-a) ∧
    length R a 0 - length R a (1/2) = 4*π*a := by
  have h₁ : cos (2*π*0) = 1 := by simp
  have h₂ : cos (2*π*(1/2)) = -1 := by
    rw [show 2*π*(1/2) = π by ring, cos_pi]
  have h₃ : length R a 0 = 2*π*(R+a) := by
    have e := length_eq R a 0 (by rw [h₁]; linarith)
    simpa [h₁] using e
  have h₄ : length R a (1/2) = 2*π*(R-a) := by
    have e := length_eq R a (1/2) (by rw [h₂]; linarith)
    rw [h₂] at e
    simpa [sub_eq_add_neg] using e
  refine ⟨closed R a _, closed R a _, h₃, h₄, ?_⟩
  rw [h₃, h₄]
  ring

end

end Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing1.Tyre
