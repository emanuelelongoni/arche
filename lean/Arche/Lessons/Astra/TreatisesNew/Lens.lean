import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Lessons.Astra.TreatisesNew.Lens

open Set

variable {u v : ℝ} {f d G : ℝ → ℝ}

/-- The mean value theorem supplies one interior point witnessing both bounds. -/
theorem chord (uv : u < v) (hd : ∀ t ∈ Icc u v, HasDerivAt f (d t) t) :
    (∃ t ∈ Ioo u v, (f v - f u) / (v - u) ≤ d t) ∧
    (∃ t ∈ Ioo u v, d t ≤ (f v - f u) / (v - u)) := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f d uv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨⟨t, ht, he.ge⟩, ⟨t, ht, he.le⟩⟩

/-- Two arbitrary points of an interval on which the derivative is zero have equal values. -/
theorem zeroSlope (hd : ∀ t ∈ uIcc u v, HasDerivAt G 0 t) : G v = G u := by
  have aux (a b : ℝ) (ab : a < b) (h : ∀ t ∈ Icc a b, HasDerivAt G 0 t) : G b = G a := by
    obtain ⟨⟨_, _, h₁⟩, ⟨_, _, h₂⟩⟩ := chord (d := fun _ => 0) ab h
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (le_antisymm h₁ h₂)).resolve_right
      (sub_ne_zero.mpr ab.ne'))
  rcases lt_trichotomy u v with h | rfl | h
  · rw [uIcc_of_le h.le] at hd
    exact aux u v h hd
  · rfl
  · rw [uIcc_of_ge h.le] at hd
    exact (aux v u h hd).symm

/-- The area has slope f. A primitive differs from the area by a constant. -/
theorem area (hf : Continuous f) (u : ℝ) :
    (∀ x : ℝ, HasDerivAt (fun y => ∫ t in u..y, f t) (f x) x) ∧
    (∀ (G : ℝ → ℝ) (v : ℝ), (∀ x ∈ uIcc u v, HasDerivAt G (f x) x) →
      (∫ t in u..v, f t) = G v - G u) := by
  have h (x : ℝ) : HasDerivAt (fun y => ∫ t in u..y, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable u x)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  refine ⟨h, fun G v hG => ?_⟩
  have e := zeroSlope (u := u) (v := v) (G := fun y => G y - ∫ t in u..y, f t)
    (fun x hx => by
      have dh := (hG x hx).sub (h x)
      rw [sub_self] at dh
      exact dh)
  change G v - (∫ t in u..v, f t) = G u - (∫ t in u..u, f t) at e
  rw [intervalIntegral.integral_same, sub_zero] at e
  linarith only [e]

/-- Newton's step for the positive square root of two and its exact error. -/
theorem newton (x : ℝ) (hx : x ≠ 0) :
    x - (x ^ 2 - 2) / (2 * x) = (x + 2 / x) / 2 ∧
    (x + 2 / x) / 2 - Real.sqrt 2 = (x - Real.sqrt 2) ^ 2 / (2 * x) := by
  constructor
  · field_simp
    ring
  · field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Arche.Lessons.Astra.TreatisesNew.Lens
