import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `ana.plane.two-parts.proof`.

A map that is linear over the real numbers is a term of `ℂ →ₗ[ℝ] ℂ`. The circle `|h| = 1` is
`Metric.sphere 0 1`.
-/

namespace Arche.Lessons.Next.CxPlane.TwoParts

open Complex ComplexConjugate Metric Set

/-- The first number, `a = (A(1) - i A(i)) / 2`. -/
noncomputable def first (A : ℂ →ₗ[ℝ] ℂ) : ℂ := 1 / 2 * (A 1 - I * A I)

/-- The second number, `b = (A(1) + i A(i)) / 2`. -/
noncomputable def second (A : ℂ →ₗ[ℝ] ℂ) : ℂ := 1 / 2 * (A 1 + I * A I)

/-- The point `(|a| + |b|) cos s + i (|a| - |b|) sin s` of an ellipse with its axes on the axes. -/
noncomputable def ellipse (a b : ℂ) (s : ℝ) : ℂ :=
  (((‖a‖ + ‖b‖) * Real.cos s : ℝ) : ℂ) + I * (((‖a‖ - ‖b‖) * Real.sin s : ℝ) : ℂ)

/-- Step 1, existence. -/
theorem decompose (A : ℂ →ₗ[ℝ] ℂ) (h : ℂ) : A h = first A * h + second A * conj h := by
  have e : h = h.re • (1 : ℂ) + h.im • I := by simp [real_smul]
  have h₁ : A h = h.re * A 1 + h.im * A I := by
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]
  have h₂ : conj h = h.re - h.im * I := by
    apply Complex.ext <;> simp
  rw [h₁, h₂, first, second]
  conv_rhs => rw [← re_add_im h]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  push_cast
  linear_combination ((h.im : ℂ) * A I) * I_sq

/-- Step 1, uniqueness: the values at `1` and `i` determine the two numbers. -/
theorem unique (A : ℂ →ₗ[ℝ] ℂ) (a b : ℂ) (h : ∀ z, A z = a * z + b * conj z) :
    a = first A ∧ b = second A := by
  have h₁ := h 1
  have h₂ := h I
  rw [map_one conj, mul_one, mul_one] at h₁
  rw [conj_I] at h₂
  rw [first, second, h₁, h₂]
  constructor
  · linear_combination (1 / 2 * (a - b)) * I_sq
  · linear_combination (-1 / 2 * (a - b)) * I_sq

/-- Step 3: with `h = e^{it}` the value is a point of the ellipse, turned by `c`. -/
theorem turn (a b : ℂ) (t : ℝ) :
    a * exp (t * I) + b * conj (exp (t * I)) =
      exp (((arg a + arg b) / 2 : ℝ) * I) * ellipse a b (t + (arg a - arg b) / 2) := by
  have ha := norm_mul_exp_arg_mul_I a
  have hb := norm_mul_exp_arg_mul_I b
  have hc : conj (exp (t * I)) = exp (-(t * I)) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have he : ∀ s : ℝ, ellipse a b s = ‖a‖ * exp (s * I) + ‖b‖ * exp (-(s * I)) := by
    intro s
    rw [ellipse, ← neg_mul, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
    push_cast
    ring
  rw [he, mul_add, hc]
  conv_lhs => rw [← ha, ← hb]
  rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add, mul_left_comm, ← exp_add, mul_left_comm,
    ← exp_add]
  push_cast
  ring_nf

/-- The square of the absolute value on the ellipse. -/
theorem norm_sq_ellipse (a b : ℂ) (s : ℝ) : ‖ellipse a b s‖ ^ 2 =
    (‖a‖ + ‖b‖) ^ 2 * Real.cos s ^ 2 + (‖a‖ - ‖b‖) ^ 2 * Real.sin s ^ 2 := by
  rw [← normSq_eq_norm_sq, ellipse, mul_comm I, normSq_add_mul_I]
  ring

/-- The points of the circle are the numbers `e^{it}`. -/
theorem circle (h : ℂ) : h ∈ sphere (0 : ℂ) 1 ↔ ∃ t : ℝ, exp (t * I) = h := by
  rw [mem_sphere_zero_iff_norm]
  exact ⟨fun e => ⟨arg h, by simpa [e] using norm_mul_exp_arg_mul_I h⟩,
    fun ⟨t, e⟩ => e ▸ norm_exp_ofReal_mul_I t⟩

/-- `ana.plane.two-parts`, all three parts. -/
theorem twoParts (A : ℂ →ₗ[ℝ] ℂ) :
    -- (a) exactly one pair, with the formulas `first` and `second`
    (∀ a b : ℂ, (∀ h, A h = a * h + b * conj h) ↔
      a = 1 / 2 * (A 1 - I * A I) ∧ b = 1 / 2 * (A 1 + I * A I)) ∧
    ∀ a b : ℂ, (∀ h, A h = a * h + b * conj h) →
      -- (b)
      List.TFAE [∃ L : ℂ →ₗ[ℂ] ℂ, ∀ h, L h = A h, ∀ h, A (I * h) = I * A h, b = 0] ∧
      -- (c)
      (∃ c : ℂ, ‖c‖ = 1 ∧ A '' sphere 0 1 = range fun s : ℝ =>
        c * ((‖a‖ + ‖b‖) * Real.cos s + I * ((‖a‖ - ‖b‖) * Real.sin s))) ∧
      IsGreatest ((fun h => ‖A h‖) '' sphere 0 1) (‖a‖ + ‖b‖) ∧
      IsLeast ((fun h => ‖A h‖) '' sphere 0 1) |‖a‖ - ‖b‖| := by
  refine ⟨fun a b => ⟨unique A a b, ?_⟩, fun a b hA => ⟨?_, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩ h
    exact decompose A h
  · tfae_have 1 → 2 := by
      rintro ⟨L, hL⟩ h
      rw [← hL, ← hL, ← smul_eq_mul, map_smul, smul_eq_mul]
    tfae_have 2 → 3 := by
      intro h
      have h₁ := h 1
      rw [mul_one] at h₁
      rw [(unique A a b hA).2, second, h₁]
      linear_combination (1 / 2 * A 1) * I_sq
    tfae_have 3 → 1 := by
      intro h
      exact ⟨LinearMap.mulLeft ℂ a, fun z => by simp [hA, h]⟩
    tfae_finish
  · set c : ℂ := exp (((arg a + arg b) / 2 : ℝ) * I) with hc
    have nc : ‖c‖ = 1 := norm_exp_ofReal_mul_I _
    have val : ∀ t : ℝ, A (exp (t * I)) = c * ellipse a b (t + (arg a - arg b) / 2) :=
      fun t => by rw [hA, turn]
    have img : A '' sphere 0 1 = range fun s : ℝ => c * ellipse a b s := by
      ext z
      constructor
      · rintro ⟨h, hh, rfl⟩
        obtain ⟨t, rfl⟩ := (circle h).1 hh
        exact ⟨_, (val t).symm⟩
      · rintro ⟨s, rfl⟩
        refine ⟨_, (circle _).2 ⟨s - (arg a - arg b) / 2, rfl⟩, ?_⟩
        rw [val, sub_add_cancel]
    have nimg : (fun h => ‖A h‖) '' sphere 0 1 = range fun s : ℝ => ‖ellipse a b s‖ := by
      rw [← image_image (fun z : ℂ => ‖z‖) A, img, ← range_comp]
      congr 1
      ext s
      simp [nc]
    have hle : (‖a‖ - ‖b‖) ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]
    have pos : 0 ≤ ‖a‖ + ‖b‖ := by positivity
    refine ⟨⟨c, nc, ?_⟩, ?_, ?_⟩
    · rw [img]
      simp only [ellipse]
      push_cast
      rfl
    · rw [nimg]
      refine ⟨⟨0, ?_⟩, ?_⟩
      · rw [← abs_of_nonneg pos, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
          norm_sq_ellipse]
        simp
      · rintro _ ⟨s, rfl⟩
        refine abs_le_of_sq_le_sq' ?_ pos |>.2
        rw [norm_sq_ellipse]
        nlinarith [Real.sin_sq_add_cos_sq s, sq_nonneg (Real.sin s)]
    · rw [nimg]
      refine ⟨⟨Real.pi / 2, ?_⟩, ?_⟩
      · rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, norm_sq_ellipse]
        simp
      · rintro _ ⟨s, rfl⟩
        refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [norm_sq_ellipse]
        nlinarith [Real.sin_sq_add_cos_sq s, sq_nonneg (Real.cos s)]

end Arche.Lessons.Next.CxPlane.TwoParts
