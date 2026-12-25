import Mathlib.Algebra.Module.Rat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SettlingDown.Claim8

/-!
Certificate for the claim `m8` of `dev.top.filters.extend.settling-down`: the problem "Which
continuous maps respect addition?".
-/

/-- The first part: `f t = f 1 * t` for rational `t`. -/
theorem rational {f : ℝ → ℝ} (hf : ∀ x y, f (x + y) = f x + f y) (t : ℚ) : f t = f 1 * t := by
  have h := map_rat_smul (AddMonoidHom.mk' f hf) t (1 : ℝ)
  simp only [AddMonoidHom.mk'_apply, Rat.smul_def, mul_one] at h
  rw [h, mul_comm]

/-- The third part: continuity at one point `p` gives one `δ` for all points. -/
theorem uniform {f : ℝ → ℝ} (hf : ∀ x y, f (x + y) = f x + f y) {p : ℝ} (hp : ContinuousAt f p) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → |f x - f y| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hp ε hε
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have h1 : |f (p + (x - y)) - f p| < ε := h (by rwa [Real.dist_eq, add_sub_cancel_left])
  have h2 : f x = f (x - y) + f y := by rw [← hf, sub_add_cancel]
  rwa [hf, add_sub_cancel_left, eq_sub_of_add_eq h2.symm] at h1

/-- The claim `m8`. -/
theorem certificate (f : ℝ → ℝ) (hf : ∀ x y, f (x + y) = f x + f y) :
    (∀ t : ℚ, f t = f 1 * t) ∧
    (Continuous f → ∀ t : ℝ, f t = f 1 * t) ∧
    ((∃ p, ContinuousAt f p) →
      (∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → |f x - f y| < ε) ∧ ∀ t : ℝ, f t = f 1 * t) := by
  have second : Continuous f → ∀ t : ℝ, f t = f 1 * t := fun hc =>
    congrFun (Rat.denseRange_cast.equalizer hc (by fun_prop) (funext (rational hf)))
  refine ⟨rational hf, second, fun ⟨p, hp⟩ => ⟨uniform hf hp, second ?_⟩⟩
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, h⟩ := uniform hf hp ε hε
  exact ⟨δ, hδ, fun y hy => h y x hy⟩

end Arche.Developments.SettlingDown.Claim8
