import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `ana.plane.false-boundary.witness`.

`∮ w in C(0, r), f w` is Mathlib's integral over the circle `r e^{it}`, `0 ≤ t ≤ 2π`. A function on
the circle is a function on `ℂ` of which only the values on `sphere 0 1` matter.
-/

namespace Arche.Lessons.Next.CxPlane.FalseBoundary

open Complex ComplexConjugate Metric Set

/-- `F` is continuous on the closed disc, holomorphic in the open disc, and has the values `g` on
the circle. -/
def Extends (F g : ℂ → ℂ) : Prop :=
  ContinuousOn F (closedBall 0 1) ∧ DifferentiableOn ℂ F (ball 0 1) ∧ EqOn F g (sphere 0 1)

/-- `ana.plane.false-boundary`, the refuted claim. -/
def Claim : Prop := ∀ g : ℂ → ℂ, ContinuousOn g (sphere 0 1) → ∃ F : ℂ → ℂ, Extends F g

/-- The integral over every circle in the closed disc is `0`. -/
theorem integral_zero {F : ℂ → ℂ} (hc : ContinuousOn F (closedBall 0 1))
    (hd : DifferentiableOn ℂ F (ball 0 1)) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    (∮ w in C(0, r), F w) = 0 := by
  have c : ContinuousOn F (closedBall 0 r) := hc.mono (closedBall_subset_closedBall h₁)
  have d : ∀ w ∈ ball (0 : ℂ) r \ ∅, DifferentiableAt ℂ F w := by
    intro w hw
    exact (hd.mono (ball_subset_ball h₁)).differentiableAt (isOpen_ball.mem_nhds hw.1)
  exact circleIntegral_eq_zero_of_differentiable_on_off_countable h₀ countable_empty c d

/-- What is true: values that extend are orthogonal to all powers with `k ≥ 0`. -/
theorem moments {F g : ℂ → ℂ} (h : Extends F g) (k : ℕ) : (∮ w in C(0, 1), g w * w ^ k) = 0 := by
  obtain ⟨hc, hd, he⟩ := h
  have c : ContinuousOn (fun w => F w * w ^ k) (closedBall 0 1) :=
    hc.mul (continuous_pow k).continuousOn
  have d : DifferentiableOn ℂ (fun w => F w * w ^ k) (ball 0 1) :=
    hd.mul (differentiable_pow k).differentiableOn
  refine Eq.trans ?_ (integral_zero c d zero_le_one le_rfl)
  exact circleIntegral.integral_congr zero_le_one fun w hw => by simp only [he hw]

/-- On the circle the conjugate is the inverse. -/
theorem conj_eq {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) : conj w = w⁻¹ := by
  rw [mem_sphere_zero_iff_norm] at hw
  rw [inv_def, normSq_eq_norm_sq, hw]
  simp

/-- The integral of the conjugate over the circle. -/
theorem integral_conj : (∮ w in C(0, 1), conj w) = 2 * Real.pi * I := by
  rw [← circleIntegral.integral_sub_center_inv 0 one_ne_zero]
  exact circleIntegral.integral_congr zero_le_one fun w hw => by simp only [conj_eq hw, sub_zero]

/-- The integral that Cauchy's formula makes of `1 / w` is `0` for every point of the disc. -/
theorem integral_kernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∮ w in C(0, 1), 1 / (w * (w - z))) = 0 := by
  by_cases h : z = 0
  · subst h
    refine Eq.trans ?_ (circleIntegral.integral_sub_zpow_of_ne (n := -2) (by decide) 0 0 1)
    refine circleIntegral.integral_congr zero_le_one fun w _ => ?_
    simp only [sub_zero, zpow_neg, one_div]
    norm_cast
    rw [sq]
  · have ci : ∀ a ∈ ball (0 : ℂ) 1, CircleIntegrable (fun w => (w - a)⁻¹) 0 1 := by
      intro a ha
      refine circleIntegrable_sub_inv_iff.2 (Or.inr ?_)
      rw [abs_one]
      exact fun hs => (mem_ball.1 ha).ne hs
    have h₀ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have e : EqOn (fun w => 1 / (w * (w - z))) (fun w => z⁻¹ * ((w - z)⁻¹ - (w - 0)⁻¹))
        (sphere 0 1) := by
      intro w hw
      have hw₀ : w ≠ 0 := ne_of_mem_sphere hw one_ne_zero
      have hwz : w - z ≠ 0 := by
        rw [sub_ne_zero]
        rintro rfl
        exact (mem_ball.1 hz).ne hw
      simp only [sub_zero]
      field_simp
      ring
    rw [circleIntegral.integral_congr zero_le_one e, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub (ci z hz) (ci 0 h₀),
      circleIntegral.integral_sub_inv_of_mem_ball hz,
      circleIntegral.integral_sub_inv_of_mem_ball h₀, sub_self, mul_zero]

/-- `ana.plane.false-boundary.witness`: the conjugate on the circle refutes the claim. -/
theorem falseBoundary :
    ContinuousOn (fun w : ℂ => conj w) (sphere 0 1) ∧
    -- the contradiction: `0` for every extension, but `2πi` for the conjugate
    (∀ F g : ℂ → ℂ, Extends F g → ∀ r : ℝ, 0 < r → r ≤ 1 → (∮ w in C(0, r), F w) = 0) ∧
    (∮ w in C(0, 1), conj w) = 2 * Real.pi * I ∧
    (¬∃ F : ℂ → ℂ, Extends F fun w => conj w) ∧
    -- what the formula gives: the function `0`, which has nowhere on the circle the right value
    (∀ z ∈ ball (0 : ℂ) 1,
      1 / (2 * Real.pi * I) * (∮ w in C(0, 1), conj w / (w - z)) = 0 ∧
      1 / (2 * Real.pi * I) * (∮ w in C(0, 1), 1 / (w * (w - z))) = 0) ∧
    (∀ w ∈ sphere (0 : ℂ) 1, conj w ≠ 0) ∧
    -- what is true
    (∀ F g : ℂ → ℂ, Extends F g → ∀ k : ℕ, (∮ w in C(0, 1), g w * w ^ k) = 0) ∧
    -- the claim is false
    ¬Claim := by
  have no : ¬∃ F : ℂ → ℂ, Extends F fun w => conj w := by
    rintro ⟨F, h⟩
    have := moments h 0
    simp only [pow_zero, mul_one] at this
    rw [integral_conj] at this
    exact two_pi_I_ne_zero this
  refine ⟨continuous_conj.continuousOn, fun F g h r h₀ h₁ => integral_zero h.1 h.2.1 h₀.le h₁,
    integral_conj, no, fun z hz => ⟨?_, ?_⟩, fun w hw => ?_, fun F g h k => moments h k,
    fun h => no (h _ continuous_conj.continuousOn)⟩
  · have e : (∮ w in C(0, 1), conj w / (w - z)) = ∮ w in C(0, 1), 1 / (w * (w - z)) := by
      refine circleIntegral.integral_congr zero_le_one fun w hw => ?_
      simp only [conj_eq hw]
      rw [one_div, mul_inv, div_eq_mul_inv]
    rw [e, integral_kernel hz, mul_zero]
  · rw [integral_kernel hz, mul_zero]
  · rw [conj_eq hw]
    exact inv_ne_zero (ne_of_mem_sphere hw one_ne_zero)

end Arche.Lessons.Next.CxPlane.FalseBoundary
