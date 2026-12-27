import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet4.Carry
open Complex
open scoped ComplexConjugate
noncomputable section

def flat (P Q R : ℂ) : Prop := P = Q ∨ ∃ t : ℝ, R = P + t • (Q-P)

def sends (P Q R S T U : ℂ) (f : ℂ → ℂ) : Prop := f P = S ∧ f Q = T ∧ f R = U

def carries (P Q R S T U : ℂ) (c : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, Function.Bijective f ∧ sends P Q R S T U f ∧
    ∀ x y, dist (f x) (f y) = c * dist x y

def sides (P Q R S T U : ℂ) (c : ℝ) : Prop :=
  dist T S = c * dist Q P ∧ dist U S = c * dist R P ∧ dist U T = c * dist R Q

lemma two (z w : ℂ) (a : ‖w‖ = ‖z‖) (b : ‖w-1‖ = ‖z-1‖) :
    w = z ∨ w = conj z := by
  replace a := congrArg (fun r : ℝ => r^2) a
  replace b := congrArg (fun r : ℝ => r^2) b
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero] at a b
  have hr : w.re = z.re := by linarith
  rw [hr] at a
  have k : (w.im - z.im) * (w.im + z.im) = 0 := by linarith
  rcases mul_eq_zero.mp k with h | h
  · exact Or.inl (Complex.ext hr (sub_eq_zero.mp h))
  · exact Or.inr (Complex.ext hr (show w.im = -z.im by linarith))

variable {P Q R S T U : ℂ} {c : ℝ}

lemma ratios (h : P ≠ Q) (k : S ≠ T) (hc : 0 < c) (hs : sides P Q R S T U c) :
    (U-S)/(T-S) = (R-P)/(Q-P) ∨ (U-S)/(T-S) = conj ((R-P)/(Q-P)) := by
  obtain ⟨a,b,d⟩ := hs
  simp only [dist_eq_norm] at a b d
  apply two
  · rw [norm_div, norm_div, a, b, mul_div_mul_left _ _ hc.ne']
  · rw [div_sub_one (sub_ne_zero.mpr k.symm), div_sub_one (sub_ne_zero.mpr h.symm),
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, norm_div, norm_div, a, d,
      mul_div_mul_left _ _ hc.ne']

lemma byRatio (h : P ≠ Q) (k : S ≠ T) (hs : dist T S = c * dist Q P)
    (σ : ℂ ≃+* ℂ) (hn : ∀ z, ‖σ z‖ = ‖z‖)
    (eq : (U-S)/(T-S) = σ ((R-P)/(Q-P))) : carries P Q R S T U c := by
  have hp := sub_ne_zero.mpr h.symm
  have ht := sub_ne_zero.mpr k.symm
  let f := fun x : ℂ => S + σ ((x-P)/(Q-P)) * (T-S)
  have bij : Function.Bijective f := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y => P + σ.symm ((y-S)/(T-S)) * (Q-P), ?_, ?_⟩
    · intro x
      simp [f, hp, ht]
    · intro y
      simp [f, hp, ht, -map_div₀]
  refine ⟨f, bij, ⟨by simp [f], by simp [f, hp, -map_div₀], ?_⟩, ?_⟩
  · unfold f
    rw [← eq, div_mul_cancel₀ _ ht, add_sub_cancel]
  · intro x y
    simp only [f, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_mul, ← map_sub,
      ← sub_div, sub_sub_sub_cancel_right, norm_mul, hn, norm_div]
    rw [dist_eq_norm, dist_eq_norm] at hs
    rw [hs]
    field_simp [norm_ne_zero_iff.mpr hp]

lemma criterion (h : P ≠ Q) (k : S ≠ T) (hc : 0 < c) :
    carries P Q R S T U c ↔ sides P Q R S T U c := by
  constructor
  · rintro ⟨f, -, ⟨rfl,rfl,rfl⟩, e⟩
    exact ⟨e Q P, e R P, e R Q⟩
  · intro hs
    rcases ratios h k hc hs with e | e
    · exact byRatio h k hs.1 (RingEquiv.refl _) (fun _ => rfl) e
    · exact byRatio h k hs.1 conjAe.toRingEquiv norm_conj e

end
end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet4.Carry
