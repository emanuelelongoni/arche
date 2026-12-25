import Arche.Developments.FourCorners.Basic
import Arche.Developments.TwoAltimeters.Claim2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.ana.linearise.symmetric.four-corners`, stated in the problem
"Once round the hole".

`form p q` is the linear map that takes the step `(h, k)` to `p h + q k`. The angle of the point
`(x, y)` is Mathlib's `Complex.arg` of `x + y i`; the certificate says that it is the angle meant.
-/

namespace Arche.Developments.FourCorners.Claim6

open Basic Set Arche.Developments

/-- `p = -y / (x² + y²)` -/
noncomputable def p (z : ℝ × ℝ) : ℝ := -z.2 / (z.1 ^ 2 + z.2 ^ 2)

/-- `q = x / (x² + y²)` -/
noncomputable def q (z : ℝ × ℝ) : ℝ := z.1 / (z.1 ^ 2 + z.2 ^ 2)

/-- The rule `g` of the problem. -/
noncomputable def g (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := form (p z) (q z)

/-- The angle. -/
noncomputable def angle (z : ℝ × ℝ) : ℝ := Complex.arg ⟨z.1, z.2⟩

/-- The plane without the points `(x, 0)` with `x ≤ 0`. -/
def cutPlane : Set (ℝ × ℝ) := {z | ¬ (z.2 = 0 ∧ z.1 ≤ 0)}

theorem sq_pos {z : ℝ × ℝ} (h : z ≠ (0, 0)) : 0 < z.1 ^ 2 + z.2 ^ 2 := by
  rcases eq_or_ne z.1 0 with h1 | h1
  · have : z.2 ≠ 0 := fun h2 => h (Prod.ext h1 h2)
    positivity
  · positivity

theorem hasDerivAt_p {z : ℝ × ℝ} (h : z ≠ (0, 0)) :
    HasDerivAt (fun s => p (z.1, s)) ((z.2 ^ 2 - z.1 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2) z.2 := by
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * z.2) z.2 := by simpa using hasDerivAt_pow 2 z.2
  refine ((hasDerivAt_neg z.2).fun_div (h2.const_add (z.1 ^ 2)) (sq_pos h).ne').congr_deriv ?_
  ring

theorem hasDerivAt_q {z : ℝ × ℝ} (h : z ≠ (0, 0)) :
    HasDerivAt (fun s => q (s, z.2)) ((z.2 ^ 2 - z.1 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2) z.1 := by
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * z.1) z.1 := by simpa using hasDerivAt_pow 2 z.1
  refine ((hasDerivAt_id' z.1).fun_div (h2.add_const (z.2 ^ 2)) (sq_pos h).ne').congr_deriv ?_
  ring

/-- The chain rule on the circle. -/
theorem velocity {f : ℝ × ℝ → ℝ} {t : ℝ}
    (h : HasFDerivAt f (g (Real.cos t, Real.sin t)) (Real.cos t, Real.sin t)) :
    HasDerivAt (fun t => f (Real.cos t, Real.sin t)) 1 t := by
  have l : HasDerivAt (fun t => (Real.cos t, Real.sin t)) (-Real.sin t, Real.cos t) t :=
    (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  refine (HasFDerivAt.comp_hasDerivAt t (f := fun t => (Real.cos t, Real.sin t)) h l).congr_deriv ?_
  have e : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  simp only [g, form_apply, p, q, e, div_one]
  linear_combination e

/-- A function with the velocity 1 grows by the length of the time. -/
theorem growth {u : ℝ → ℝ} (h : ∀ t, HasDerivAt u 1 t) (a b : ℝ) : u b - u a = b - a := by
  have d : ∀ t, HasDerivAt (fun t => u t - t) 0 t := fun t =>
    ((h t).fun_sub (hasDerivAt_id' t)).congr_deriv (sub_self 1)
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) b a
  linarith

theorem circle_ne (t : ℝ) : (Real.cos t, Real.sin t) ≠ ((0, 0) : ℝ × ℝ) := by
  intro h
  have := Real.cos_sq_add_sin_sq t
  rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] at this
  norm_num at this

theorem norm_eq (z : ℝ × ℝ) : ‖(⟨z.1, z.2⟩ : ℂ)‖ = √(z.1 ^ 2 + z.2 ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk, pow_two, pow_two]

theorem hasFDerivAt_angle {z : ℝ × ℝ} (hz : z ∈ cutPlane) : HasFDerivAt angle (g z) z := by
  have h := (TwoAltimeters.Claim2.hasFDerivAt_arg (z := ⟨z.1, z.2⟩) hz).comp z
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt
  refine HasFDerivAt.congr_fderiv (f := angle) h ?_
  ext <;> simp [g, form, p, q, TwoAltimeters.Claim2.D, Complex.normSq_mk, pow_two]

/-- On the right half of the plane the angle is `arctan (y / x)`. -/
theorem angle_right {x : ℝ} (y : ℝ) (hx : 0 < x) : angle (x, y) = Real.arctan (y / x) := by
  have h := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx : 0 < (⟨x, y⟩ : ℂ).re ∨ _))
  exact (Real.arctan_eq_of_tan_eq (Complex.tan_arg ⟨x, y⟩) h).symm

/-- The tangent of `π/2` minus the angle is `x / y`. -/
theorem tan_complement (x y : ℝ) : Real.tan (Real.pi / 2 - angle (x, y)) = x / y := by
  rw [Real.tan_pi_div_two_sub, angle, Complex.tan_arg, inv_div]

/-- On the upper half of the plane the angle is `π/2 - arctan (x / y)`. -/
theorem angle_upper (x : ℝ) {y : ℝ} (hy : 0 < y) :
    angle (x, y) = Real.pi / 2 - Real.arctan (x / y) := by
  have h0 : 0 < angle (x, y) := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hy.le) fun h => ?_
    exact hy.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have h1 : angle (x, y) < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr hy.ne')
  rw [Real.arctan_eq_of_tan_eq (tan_complement x y) ⟨by linarith, by linarith⟩]
  ring

/-- On the lower half of the plane the angle is `-π/2 - arctan (x / y)`. -/
theorem angle_lower (x : ℝ) {y : ℝ} (hy : y < 0) :
    angle (x, y) = -(Real.pi / 2) - Real.arctan (x / y) := by
  have h0 : angle (x, y) < 0 := Complex.arg_neg_iff.2 hy
  have h1 : -Real.pi < angle (x, y) := Complex.neg_pi_lt_arg _
  have t : Real.tan (Real.pi / 2 - angle (x, y) - Real.pi) = x / y := by
    rw [Real.tan_sub_pi, tan_complement]
  rw [Real.arctan_eq_of_tan_eq t ⟨by linarith, by linarith⟩]
  ring

/-- The claim `m6`. -/
theorem certificate :
    -- `g` takes the step `(h, k)` to `(-y h + x k) / (x² + y²)`
    (∀ x y h k : ℝ, g (x, y) (h, k) = (-y * h + x * k) / (x ^ 2 + y ^ 2)) ∧
    -- `g` passes the test
    (∀ z : ℝ × ℝ, z ≠ (0, 0) →
      HasDerivAt (fun s => p (z.1, s)) ((z.2 ^ 2 - z.1 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2) z.2 ∧
      HasDerivAt (fun s => q (s, z.2)) ((z.2 ^ 2 - z.1 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2) z.1) ∧
    -- where a function has the derivative `g` at a point of the circle, its velocity there is 1
    (∀ (f : ℝ × ℝ → ℝ) (t : ℝ),
      HasFDerivAt f (g (Real.cos t, Real.sin t)) (Real.cos t, Real.sin t) →
      HasDerivAt (fun t => f (Real.cos t, Real.sin t)) 1 t) ∧
    -- a function with the velocity 1 grows by `2π` from 0 to `2π`
    (∀ u : ℝ → ℝ, (∀ t, HasDerivAt u 1 t) → u (2 * Real.pi) - u 0 = 2 * Real.pi) ∧
    -- but the two points are equal
    ((Real.cos (2 * Real.pi), Real.sin (2 * Real.pi)) = (Real.cos 0, Real.sin 0)) ∧
    -- so no function on the plane without the origin has the derivative `g`
    (¬ ∃ f : ℝ × ℝ → ℝ, ∀ z, z ≠ (0, 0) → HasFDerivAt f (g z) z) ∧
    -- on the cut plane each point has exactly one angle in `(-π, π)`, and it has the derivative `g`
    IsOpen cutPlane ∧
    (∀ z ∈ cutPlane, (∀ θ : ℝ, (θ ∈ Ioo (-Real.pi) Real.pi ∧
        z.1 = √(z.1 ^ 2 + z.2 ^ 2) * Real.cos θ ∧ z.2 = √(z.1 ^ 2 + z.2 ^ 2) * Real.sin θ) ↔
          θ = angle z) ∧
      HasFDerivAt angle (g z) z) ∧
    -- the three formulas for this angle
    (∀ x y : ℝ, 0 < x → angle (x, y) = Real.arctan (y / x)) ∧
    (∀ x y : ℝ, 0 < y → angle (x, y) = Real.pi / 2 - Real.arctan (x / y)) ∧
    (∀ x y : ℝ, y < 0 → angle (x, y) = -(Real.pi / 2) - Real.arctan (x / y)) := by
  have round : (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi)) = (Real.cos 0, Real.sin 0) := by
    simp
  have grow : ∀ u : ℝ → ℝ, (∀ t, HasDerivAt u 1 t) → u (2 * Real.pi) - u 0 = 2 * Real.pi :=
    fun u hu => by simpa using growth hu 0 (2 * Real.pi)
  refine ⟨fun x y h k => ?_, fun z hz => ⟨hasDerivAt_p hz, hasDerivAt_q hz⟩,
    fun f t => velocity, grow, round, ?_, ?_, fun z hz => ⟨fun θ => ?_, hasFDerivAt_angle hz⟩,
    fun _ y hx => angle_right y hx, fun x _ hy => angle_upper x hy, fun x _ hy => angle_lower x hy⟩
  · simp only [g, form_apply, p, q]
    ring
  · rintro ⟨f, hf⟩
    have := grow _ fun t => velocity (hf _ (circle_ne t))
    simp only [round, sub_self] at this
    linarith [Real.pi_pos]
  · exact TwoAltimeters.Claim2.certificate.1.preimage Complex.equivRealProdCLM.symm.continuous
  · have := (TwoAltimeters.Claim2.certificate.2.1 ⟨z.1, z.2⟩ hz).2 θ
    rw [norm_eq] at this
    exact this

end Arche.Developments.FourCorners.Claim6
