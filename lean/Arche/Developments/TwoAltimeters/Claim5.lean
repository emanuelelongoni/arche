import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.ana.linearise.antiderivatives.two-altimeters`, stated in the
section "One value is enough", the rule `-yh + xk`.
-/

namespace Arche.Developments.TwoAltimeters.Claim5

open Set

/-- The rule: at `(x, y)` it takes the step `(h, k)` to `-yh + xk`. -/
noncomputable def rule (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (-z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- A function of the time with the constant slope `c` gains `c` from 0 to 1. -/
theorem gain {u : ℝ → ℝ} {c : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u c t) : u 1 - u 0 = c := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => u t - t * c)
    (f' := fun _ => 0) (C := 0) (fun t ht => by
      have := (h t ht).sub ((hasDerivAt_id t).mul_const c)
      rw [one_mul, sub_self] at this
      exact this.hasDerivWithinAt) (fun t _ => by simp)
  have := norm_le_zero_iff.1 key
  linarith

/-- The slope along a line in the direction `v`. -/
theorem slope {f : ℝ × ℝ → ℝ} (a v : ℝ × ℝ) (t : ℝ) (h : HasFDerivAt f (rule (a + t • v)) (a + t • v)) :
    HasDerivAt (fun s : ℝ => f (a + s • v)) (rule (a + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ => a + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  exact h.comp_hasDerivAt t hline

/-- First to the right and then up: the gain is 1. -/
theorem right_up {f : ℝ × ℝ → ℝ} (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (rule (t, 0)) (t, 0))
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (rule (1, t)) (1, t)) :
    f (1, 0) - f (0, 0) = 0 ∧ f (1, 1) - f (1, 0) = 1 := by
  constructor
  · exact gain (u := fun s => f (s, 0)) (c := 0) fun t ht => by
      simpa [rule] using slope (0, 0) (1, 0) t (by simpa using h1 t ht)
  · exact gain (u := fun s => f (1, s)) (c := 1) fun t ht => by
      simpa [rule] using slope (1, 0) (0, 1) t (by simpa using h2 t ht)

/-- First up and then to the right: the gain is -1. -/
theorem up_right {f : ℝ × ℝ → ℝ} (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (rule (0, t)) (0, t))
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (rule (t, 1)) (t, 1)) :
    f (0, 1) - f (0, 0) = 0 ∧ f (1, 1) - f (0, 1) = -1 := by
  constructor
  · exact gain (u := fun s => f (0, s)) (c := 0) fun t ht => by
      simpa [rule] using slope (0, 0) (0, 1) t (by simpa using h1 t ht)
  · exact gain (u := fun s => f (s, 1)) (c := -1) fun t ht => by
      simpa [rule] using slope (0, 1) (1, 0) t (by simpa using h2 t ht)

/-- The claim `m5`. In the two parts about the ways the derivative is only prescribed on the way. -/
theorem certificate :
    (∀ x y h k : ℝ, rule (x, y) (h, k) = -y * h + x * k) ∧
    -- the rule is continuous
    Continuous rule ∧
    -- first to the right and then up
    (∀ f : ℝ × ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (rule (t, 0)) (t, 0)) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (rule (1, t)) (1, t)) → f (1, 1) - f (0, 0) = 1) ∧
    -- first up and then to the right
    (∀ f : ℝ × ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (rule (0, t)) (0, t)) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (rule (t, 1)) (t, 1)) → f (1, 1) - f (0, 0) = -1) ∧
    -- there is no such function on the plane
    ¬ ∃ f : ℝ × ℝ → ℝ, ∀ z, HasFDerivAt f (rule z) z := by
  refine ⟨fun x y h k => by simp [rule], by unfold rule; fun_prop, fun f h1 h2 => ?_,
    fun f h1 h2 => ?_, ?_⟩
  · linarith [(right_up h1 h2).1, (right_up h1 h2).2]
  · linarith [(up_right h1 h2).1, (up_right h1 h2).2]
  · rintro ⟨f, hf⟩
    have a := right_up (fun t _ => hf (t, 0)) (fun t _ => hf (1, t))
    have b := up_right (fun t _ => hf (0, t)) (fun t _ => hf (t, 1))
    linarith [a.1, a.2, b.1, b.2]

end Arche.Developments.TwoAltimeters.Claim5
