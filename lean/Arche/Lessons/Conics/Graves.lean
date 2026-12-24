import Arche.Lessons.Conics.Confocal
import Arche.Lessons.Conics.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# A string around an ellipse

Certificate for `geo.conics.graves.proof`. The inner ellipse is described by the directions of
its normals. The length of the string is a function of the point `P` and of the two directions
`ψ₁`, `ψ₂`; its derivatives with respect to the directions are `0`, and `P` moves at right
angles to the bisector.
-/

namespace Arche.Lessons.Conics.Graves

open Real Set Arche.Lessons.Conics.Focal
open Arche.Lessons.Conics.Reflection (tangent)
open Arche.Lessons.Conics.Confocal (hasDerivAt_plane)

variable {a b : ℝ}

/-! ### Step 1: the inner ellipse by its normals -/

/-- The number `H(ψ)`: the distance of the tangent with the normal direction `ψ` from `0`. -/
noncomputable def H (a b ψ : ℝ) : ℝ := √(a ^ 2 * cos ψ ^ 2 + b ^ 2 * sin ψ ^ 2)

/-- The derivative `H'`. -/
noncomputable def H₁ (a b ψ : ℝ) : ℝ := (b ^ 2 - a ^ 2) * (sin ψ * cos ψ) / H a b ψ

/-- The second derivative `H''`. -/
noncomputable def H₂ (a b ψ : ℝ) : ℝ := a ^ 2 * b ^ 2 / H a b ψ ^ 3 - H a b ψ

/-- The point `M(ψ) = H(ψ)e(ψ) + H'(ψ)e'(ψ)`. -/
noncomputable def M (a b ψ : ℝ) : Plane :=
  !₂[H a b ψ * cos ψ + H₁ a b ψ * -sin ψ, H a b ψ * sin ψ + H₁ a b ψ * cos ψ]

theorem radicand_pos (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    0 < a ^ 2 * cos ψ ^ 2 + b ^ 2 * sin ψ ^ 2 := by
  by_cases h : cos ψ = 0
  · have : sin ψ ^ 2 = 1 := by rw [sin_sq, h]; ring
    rw [h, this]; positivity
  · positivity

theorem H_pos (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) : 0 < H a b ψ :=
  sqrt_pos.2 (radicand_pos ha hb ψ)

theorem H_sq (a b ψ : ℝ) : H a b ψ ^ 2 = a ^ 2 * cos ψ ^ 2 + b ^ 2 * sin ψ ^ 2 :=
  sq_sqrt (by positivity)

theorem hasDerivAt_H (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    HasDerivAt (H a b) (H₁ a b ψ) ψ := by
  have h := ((((hasDerivAt_cos ψ).fun_pow 2).const_mul (a ^ 2)).fun_add
    (((hasDerivAt_sin ψ).fun_pow 2).const_mul (b ^ 2))).sqrt (radicand_pos ha hb ψ).ne'
  refine h.congr_deriv ?_
  have := H_pos ha hb ψ
  unfold H₁
  change _ / (2 * H a b ψ) = _
  field_simp
  push_cast
  ring

theorem hasDerivAt_H₁ (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    HasDerivAt (H₁ a b) (H₂ a b ψ) ψ := by
  have hH := H_pos ha hb ψ
  have h := (((hasDerivAt_sin ψ).fun_mul (hasDerivAt_cos ψ)).const_mul (b ^ 2 - a ^ 2)).fun_div
    (hasDerivAt_H ha hb ψ) hH.ne'
  refine h.congr_deriv ?_
  have key : (b ^ 2 - a ^ 2) * (cos ψ ^ 2 - sin ψ ^ 2) * H a b ψ ^ 2 -
      (b ^ 2 - a ^ 2) ^ 2 * (sin ψ ^ 2 * cos ψ ^ 2) =
      a ^ 2 * b ^ 2 - (H a b ψ ^ 2) ^ 2 := by
    rw [H_sq, sin_sq]; ring
  unfold H₂ H₁
  field_simp
  linear_combination key

/-- `H + H'' = a²b²/H³`, and this is positive. -/
theorem speed_pos (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    H a b ψ + H₂ a b ψ = a ^ 2 * b ^ 2 / H a b ψ ^ 3 ∧ 0 < H a b ψ + H₂ a b ψ := by
  have h : H a b ψ + H₂ a b ψ = a ^ 2 * b ^ 2 / H a b ψ ^ 3 := by unfold H₂; ring
  have := H_pos ha hb ψ
  exact ⟨h, h ▸ by positivity⟩

/-- `M(ψ) = (a² cos ψ, b² sin ψ)/H(ψ)`. -/
theorem M_eq (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    M a b ψ = !₂[a ^ 2 * cos ψ / H a b ψ, b ^ 2 * sin ψ / H a b ψ] := by
  have hH := H_pos ha hb ψ
  have h2 := H_sq a b ψ
  have hs := sin_sq_add_cos_sq ψ
  unfold M H₁
  congr 2
  · field_simp
    rw [h2]; linear_combination (a ^ 2 * cos ψ) * hs
  · congr 1
    field_simp
    rw [h2]; linear_combination (b ^ 2 * sin ψ) * hs

/-- `M'(ψ) = (H + H'')e'(ψ)`, so the speed is `H + H''`. -/
theorem hasDerivAt_M (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    HasDerivAt (M a b) ((H a b ψ + H₂ a b ψ) • (!₂[-sin ψ, cos ψ] : Plane)) ψ := by
  have h0 := hasDerivAt_H ha hb ψ
  have h1 := hasDerivAt_H₁ ha hb ψ
  have e : (H a b ψ + H₂ a b ψ) • (!₂[-sin ψ, cos ψ] : Plane) =
      !₂[(H a b ψ + H₂ a b ψ) * -sin ψ, (H a b ψ + H₂ a b ψ) * cos ψ] := by
    ext i; fin_cases i <;> rfl
  rw [e]
  refine hasDerivAt_plane ?_ ?_
  · convert (h0.fun_mul (hasDerivAt_cos ψ)).fun_add (h1.fun_mul (hasDerivAt_sin ψ).fun_neg)
      using 1
    ring
  · convert (h0.fun_mul (hasDerivAt_sin ψ)).fun_add (h1.fun_mul (hasDerivAt_cos ψ)) using 1
    ring

/-- The length of a multiple of `e'(ψ)`. -/
theorem norm_smul_e' (r ψ : ℝ) : ‖r • (!₂[-sin ψ, cos ψ] : Plane)‖ = |r| := by
  rw [norm_smul, EuclideanSpace.norm_eq, Real.norm_eq_abs]
  simp [Fin.sum_univ_two]

theorem speed (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    ‖deriv (M a b) ψ‖ = H a b ψ + H₂ a b ψ := by
  rw [(hasDerivAt_M ha hb ψ).deriv, norm_smul_e', abs_of_pos (speed_pos ha hb ψ).2]

/-- The tangent at `M(ψ)` is the line `⟨X, e(ψ)⟩ = H(ψ)`. -/
theorem mem_tangent (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) (X : Plane) :
    X ∈ tangent a b (M a b ψ) ↔ X 0 * cos ψ + X 1 * sin ψ = H a b ψ := by
  have hH := H_pos ha hb ψ
  change M a b ψ 0 * X 0 / a ^ 2 + M a b ψ 1 * X 1 / b ^ 2 = 1 ↔ _
  rw [M_eq ha hb]
  change a ^ 2 * cos ψ / H a b ψ * X 0 / a ^ 2 + b ^ 2 * sin ψ / H a b ψ * X 1 / b ^ 2 = 1 ↔ _
  rw [show a ^ 2 * cos ψ / H a b ψ * X 0 / a ^ 2 + b ^ 2 * sin ψ / H a b ψ * X 1 / b ^ 2 =
    (X 0 * cos ψ + X 1 * sin ψ) / H a b ψ by field_simp, div_eq_one_iff_eq hH.ne']

theorem M_mem (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) : M a b ψ ∈ ellipse a b := by
  have hH := H_pos ha hb ψ
  change M a b ψ 0 ^ 2 / a ^ 2 + M a b ψ 1 ^ 2 / b ^ 2 = 1
  rw [M_eq ha hb]
  change (a ^ 2 * cos ψ / H a b ψ) ^ 2 / a ^ 2 + (b ^ 2 * sin ψ / H a b ψ) ^ 2 / b ^ 2 = 1
  have h2 := H_sq a b ψ
  field_simp
  rw [h2]

/-- Two directions with a positive factor between them are the same. -/
theorem same_direction {ψ χ r : ℝ} (hr : 0 < r) (h1 : cos ψ = r * cos χ)
    (h2 : sin ψ = r * sin χ) : cos ψ = cos χ ∧ sin ψ = sin χ := by
  have h : r ^ 2 = 1 := by
    have e1 := sin_sq_add_cos_sq ψ
    have e2 := sin_sq_add_cos_sq χ
    rw [h1, h2] at e1
    linear_combination e1 - r ^ 2 * e2
  have : r = 1 := by nlinarith
  rw [h1, h2, this, one_mul, one_mul]; exact ⟨rfl, rfl⟩

theorem M_congr (ha : 0 < a) (hb : 0 < b) {ψ χ : ℝ} :
    M a b ψ = M a b χ ↔ cos ψ = cos χ ∧ sin ψ = sin χ := by
  constructor
  · intro h
    have h1 := H_pos ha hb ψ
    have h2 := H_pos ha hb χ
    rw [M_eq ha hb, M_eq ha hb] at h
    have e0 : a ^ 2 * cos ψ / H a b ψ = a ^ 2 * cos χ / H a b χ := congrArg (· 0) h
    have e1 : b ^ 2 * sin ψ / H a b ψ = b ^ 2 * sin χ / H a b χ := congrArg (· 1) h
    refine same_direction (div_pos h1 h2) ?_ ?_
    · field_simp at e0 ⊢; linarith
    · field_simp at e1 ⊢; linarith
  · rintro ⟨h1, h2⟩
    rw [M_eq ha hb, M_eq ha hb, H, H, h1, h2]

/-- A pair of numbers that is not `0` has a direction. -/
theorem direction {v w : ℝ} (h : 0 < v ^ 2 + w ^ 2) :
    ∃ ψ, v = √(v ^ 2 + w ^ 2) * cos ψ ∧ w = √(v ^ 2 + w ^ 2) * sin ψ := by
  have hz : ‖(⟨v, w⟩ : ℂ)‖ = √(v ^ 2 + w ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have h0 : (⟨v, w⟩ : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hz]; exact (sqrt_pos.2 h).ne'
  have hp := (sqrt_pos.2 h).ne'
  refine ⟨Complex.arg ⟨v, w⟩, ?_, ?_⟩
  · rw [Complex.cos_arg h0, hz]; field_simp
  · rw [Complex.sin_arg, hz]; field_simp

theorem M_surj (ha : 0 < a) (hb : 0 < b) {X : Plane} (hX : X ∈ ellipse a b) :
    ∃ ψ, M a b ψ = X := by
  have hX : X 0 ^ 2 / a ^ 2 + X 1 ^ 2 / b ^ 2 = 1 := hX
  have hpos : 0 < (X 0 / a ^ 2) ^ 2 + (X 1 / b ^ 2) ^ 2 := by
    by_contra h
    have h0 : (X 0 / a ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (X 0 / a ^ 2), sq_nonneg (X 1 / b ^ 2)]
    have h1 : (X 1 / b ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (X 0 / a ^ 2), sq_nonneg (X 1 / b ^ 2)]
    have h0' : X 0 = 0 := by simpa [ha.ne'] using h0
    have h1' : X 1 = 0 := by simpa [hb.ne'] using h1
    rw [h0', h1'] at hX; norm_num at hX
  obtain ⟨ψ, h1, h2⟩ := direction hpos
  set r := √((X 0 / a ^ 2) ^ 2 + (X 1 / b ^ 2) ^ 2)
  have hr : 0 < r := sqrt_pos.2 hpos
  have e0 : X 0 = a ^ 2 * (r * cos ψ) := by rw [← h1]; field_simp
  have e1 : X 1 = b ^ 2 * (r * sin ψ) := by rw [← h2]; field_simp
  have hH : r * H a b ψ = 1 := by
    have : (r * H a b ψ) ^ 2 = 1 := by
      rw [mul_pow, H_sq, ← hX, e0, e1]; field_simp
    have hp := mul_pos hr (H_pos ha hb ψ)
    nlinarith
  have hH' : 1 / H a b ψ = r := by
    rw [div_eq_iff (H_pos ha hb ψ).ne', hH]
  refine ⟨ψ, ?_⟩
  rw [M_eq ha hb]
  ext i
  fin_cases i
  · change a ^ 2 * cos ψ / H a b ψ = X 0
    rw [e0, ← hH']; ring
  · change b ^ 2 * sin ψ / H a b ψ = X 1
    rw [e1, ← hH']; ring

/-- Step 1. `M` runs once round the ellipse for `0 ≤ ψ < 2π`. -/
theorem step_one (ha : 0 < a) (hb : 0 < b) : BijOn (M a b) (Ico 0 (2 * π)) (ellipse a b) := by
  refine ⟨fun ψ _ => M_mem ha hb ψ, fun ψ hψ χ hχ h => ?_, fun X hX => ?_⟩
  · obtain ⟨h1, h2⟩ := (M_congr ha hb).1 h
    have h3 : (ψ : Angle) = χ := Angle.cos_sin_inj h1 h2
    obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 h3
    have hp := pi_pos
    have k0 : k = 0 := by
      have l1 : (-1 : ℝ) < k := by nlinarith [hψ.1, hψ.2, hχ.1, hχ.2]
      have l2 : (k : ℝ) < 1 := by nlinarith [hψ.1, hψ.2, hχ.1, hχ.2]
      have l1' : (-1 : ℤ) < k := by exact_mod_cast l1
      have l2' : k < (1 : ℤ) := by exact_mod_cast l2
      omega
    rw [k0] at hk
    simpa [sub_eq_zero] using hk
  · obtain ⟨ψ, hψ⟩ := M_surj ha hb hX
    refine ⟨toIcoMod two_pi_pos 0 ψ, by simpa using toIcoMod_mem_Ico two_pi_pos 0 ψ, ?_⟩
    rw [← hψ, M_congr ha hb]
    rw [toIcoMod]
    simp only [zsmul_eq_mul]
    exact ⟨cos_sub_int_mul_two_pi ψ _, sin_sub_int_mul_two_pi ψ _⟩

/-! ### Step 2: the length of the string -/

/-- `ψ₁` and `ψ₂` are the directions of the normals at the points of contact of the two
tangents from `P`, in the order `ψ₁ < ψ₂ < ψ₁ + π`. -/
def Contact (a b : ℝ) (P : Plane) (ψ₁ ψ₂ : ℝ) : Prop :=
  ψ₁ < ψ₂ ∧ ψ₂ < ψ₁ + π ∧ P ∈ tangent a b (M a b ψ₁) ∧ P ∈ tangent a b (M a b ψ₂)

/-- The scalar product `⟨P, e(ψ)⟩`. -/
noncomputable def u (P : Plane) (ψ : ℝ) : ℝ := P 0 * cos ψ + P 1 * sin ψ

/-- The scalar product `⟨P, e'(ψ)⟩`. -/
noncomputable def u' (P : Plane) (ψ : ℝ) : ℝ := P 0 * -sin ψ + P 1 * cos ψ

/-- The bilinear form with `B(V, V) = ⟨P, V⟩² - a²v² - b²w²` at two unit vectors. -/
noncomputable def B (a b : ℝ) (P : Plane) (ψ χ : ℝ) : ℝ :=
  u P ψ * u P χ - (a ^ 2 * (cos ψ * cos χ) + b ^ 2 * (sin ψ * sin χ))

theorem B_self (a b : ℝ) (P : Plane) (ψ : ℝ) : B a b P ψ ψ = u P ψ ^ 2 - H a b ψ ^ 2 := by
  rw [B, H_sq]; ring

/-- For two different tangents the scalar products of the points of contact and the normals
satisfy the strict inequality of Cauchy and Schwarz. -/
theorem cauchy (ha : 0 < a) (hb : 0 < b) {ψ χ : ℝ} (h : sin (χ - ψ) ≠ 0) :
    a ^ 2 * (cos ψ * cos χ) + b ^ 2 * (sin ψ * sin χ) < H a b ψ * H a b χ := by
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos (H_pos ha hb ψ) (H_pos ha hb χ)).le
  rw [mul_pow, H_sq, H_sq]
  have : 0 < (a * b * sin (χ - ψ)) ^ 2 := by positivity
  rw [sin_sub] at this
  nlinarith

section contact

variable {P : Plane} {ψ₁ ψ₂ : ℝ}

theorem Contact.eq (ha : 0 < a) (hb : 0 < b) (h : Contact a b P ψ₁ ψ₂) :
    u P ψ₁ = H a b ψ₁ ∧ u P ψ₂ = H a b ψ₂ :=
  ⟨(mem_tangent ha hb _ _).1 h.2.2.1, (mem_tangent ha hb _ _).1 h.2.2.2⟩

theorem Contact.sin_pos (h : Contact a b P ψ₁ ψ₂) : 0 < sin (ψ₂ - ψ₁) :=
  sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2.1])

/-- The quadratic form is a product of two sines with a negative factor, because it is `0` in
the directions `ψ₁` and `ψ₂`. -/
theorem Contact.form (ha : 0 < a) (hb : 0 < b) (h : Contact a b P ψ₁ ψ₂) :
    ∃ k < 0, ∀ ψ, B a b P ψ ψ = k * (sin (ψ - ψ₁) * sin (ψ - ψ₂)) := by
  have hs := h.sin_pos
  obtain ⟨h1, h2⟩ := h.eq ha hb
  have b1 : B a b P ψ₁ ψ₁ = 0 := by rw [B_self, h1, sub_self]
  have b2 : B a b P ψ₂ ψ₂ = 0 := by rw [B_self, h2, sub_self]
  have b12 : 0 < B a b P ψ₁ ψ₂ := by
    rw [B, h1, h2]; exact sub_pos.2 (cauchy ha hb hs.ne')
  refine ⟨-(2 * B a b P ψ₁ ψ₂ / sin (ψ₂ - ψ₁) ^ 2), by
    rw [neg_lt_zero]; positivity, fun ψ => ?_⟩
  -- `sin(ψ₂-ψ₁) e(ψ) = sin(ψ₂-ψ) e(ψ₁) + sin(ψ-ψ₁) e(ψ₂)`
  have c : sin (ψ₂ - ψ₁) * cos ψ = sin (ψ₂ - ψ) * cos ψ₁ + sin (ψ - ψ₁) * cos ψ₂ := by
    simp only [sin_sub]; ring
  have s : sin (ψ₂ - ψ₁) * sin ψ = sin (ψ₂ - ψ) * sin ψ₁ + sin (ψ - ψ₁) * sin ψ₂ := by
    simp only [sin_sub]; ring
  have key : sin (ψ₂ - ψ₁) ^ 2 * B a b P ψ ψ =
      2 * (sin (ψ₂ - ψ) * sin (ψ - ψ₁)) * B a b P ψ₁ ψ₂ := by
    have e : sin (ψ₂ - ψ₁) ^ 2 * B a b P ψ ψ =
        (P 0 * (sin (ψ₂ - ψ₁) * cos ψ) + P 1 * (sin (ψ₂ - ψ₁) * sin ψ)) ^ 2 -
          (a ^ 2 * (sin (ψ₂ - ψ₁) * cos ψ) ^ 2 + b ^ 2 * (sin (ψ₂ - ψ₁) * sin ψ) ^ 2) := by
      rw [B, u]; ring
    rw [e, c, s]
    simp only [B, u] at b1 b2 ⊢
    linear_combination sin (ψ₂ - ψ) ^ 2 * b1 + sin (ψ - ψ₁) ^ 2 * b2
  have neg : sin (ψ - ψ₂) = -sin (ψ₂ - ψ) := by rw [← sin_neg, neg_sub]
  rw [neg]
  field_simp
  linear_combination key

/-- Between the two directions `⟨P, e(ψ)⟩ > H(ψ)`. -/
theorem Contact.between (ha : 0 < a) (hb : 0 < b) (h : Contact a b P ψ₁ ψ₂) {ψ : ℝ}
    (hψ : ψ ∈ Ioo ψ₁ ψ₂) : H a b ψ < u P ψ := by
  obtain ⟨k, hk, hB⟩ := h.form ha hb
  have s1 : 0 < sin (ψ - ψ₁) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hψ.1]) (by linarith [hψ.2, h.2.1])
  have s2 : 0 < sin (ψ₂ - ψ) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hψ.2]) (by linarith [hψ.1, h.2.1])
  have pos : 0 < B a b P ψ ψ := by
    rw [hB, ← neg_sub ψ₂ ψ, sin_neg]
    nlinarith [mul_pos s1 s2]
  obtain ⟨h1, h2⟩ := h.eq ha hb
  have up : 0 < u P ψ := by
    have e : sin (ψ₂ - ψ₁) * u P ψ = sin (ψ₂ - ψ) * u P ψ₁ + sin (ψ - ψ₁) * u P ψ₂ := by
      simp only [u, sin_sub]; ring
    rw [h1, h2] at e
    have := mul_pos s2 (H_pos ha hb ψ₁)
    have := mul_pos s1 (H_pos ha hb ψ₂)
    exact (mul_pos_iff_of_pos_left h.sin_pos).1 (by rw [e]; linarith)
  rw [B_self] at pos
  exact lt_of_pow_lt_pow_left₀ 2 up.le (by linarith)

/-- Outside of the two directions `⟨P, e(ψ)⟩ < H(ψ)`. -/
theorem Contact.outside (ha : 0 < a) (hb : 0 < b) (h : Contact a b P ψ₁ ψ₂) {ψ : ℝ}
    (hψ : ψ ∈ Ioo ψ₂ (ψ₁ + 2 * π)) : u P ψ < H a b ψ := by
  obtain ⟨k, hk, hB⟩ := h.form ha hb
  have hH := H_pos ha hb ψ
  have small (hp : 0 < sin (ψ - ψ₁) * sin (ψ - ψ₂)) : u P ψ < H a b ψ := by
    have neg : B a b P ψ ψ < 0 := by rw [hB]; exact mul_neg_of_neg_of_pos hk hp
    rw [B_self] at neg
    exact lt_of_pow_lt_pow_left₀ 2 hH.le (by linarith)
  have flip (x : ℝ) : sin (ψ - x) = -sin (ψ - π - x) := by
    rw [show ψ - x = ψ - π - x + π by ring, sin_add_pi]
  rcases lt_or_ge ψ (ψ₁ + π) with h1 | h1
  · exact small (mul_pos (sin_pos_of_pos_of_lt_pi (by linarith [hψ.1, h.1]) (by linarith))
      (sin_pos_of_pos_of_lt_pi (by linarith [hψ.1]) (by linarith [h.1])))
  rcases le_or_gt ψ (ψ₂ + π) with h2 | h2
  · -- the opposite direction is between `ψ₁` and `ψ₂`
    have opp : u P ψ = -u P (ψ - π) := by
      rw [u, u, cos_sub_pi, sin_sub_pi]; ring
    have : 0 < u P (ψ - π) := by
      have hp := H_pos ha hb (ψ - π)
      rcases eq_or_lt_of_le h1 with e1 | e1
      · rw [← e1, add_sub_cancel_right, (h.eq ha hb).1]; exact H_pos ha hb _
      rcases eq_or_lt_of_le h2 with e2 | e2
      · rw [e2, add_sub_cancel_right, (h.eq ha hb).2]; exact H_pos ha hb _
      exact hp.trans (h.between ha hb ⟨by linarith, by linarith⟩)
    linarith
  · refine small ?_
    rw [flip, flip, neg_mul_neg]
    exact mul_pos (sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [hψ.2]))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hψ.2, h.1]))

theorem hasDerivAt_u (P : Plane) (ψ : ℝ) : HasDerivAt (u P) (u' P ψ) ψ :=
  ((hasDerivAt_cos ψ).const_mul (P 0)).fun_add ((hasDerivAt_sin ψ).const_mul (P 1))

/-- The signs of the derivative of `⟨P, e(ψ)⟩ - H(ψ)` at its two zeros. -/
theorem Contact.slopes (ha : 0 < a) (hb : 0 < b) (h : Contact a b P ψ₁ ψ₂) :
    0 ≤ u' P ψ₁ - H₁ a b ψ₁ ∧ u' P ψ₂ - H₁ a b ψ₂ ≤ 0 := by
  obtain ⟨h1, h2⟩ := h.eq ha hb
  constructor
  · have d := ((hasDerivAt_u P ψ₁).fun_sub (hasDerivAt_H ha hb ψ₁)).tendsto_slope_zero_right
    refine ge_of_tendsto d ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ψ₂ - ψ₁ by linarith [h.1])] with t ht
    have := h.between ha hb (ψ := ψ₁ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [h1, sub_self, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ht.1.le) (by linarith)
  · have d := ((hasDerivAt_u P ψ₂).fun_sub (hasDerivAt_H ha hb ψ₂)).tendsto_slope_zero_left
    refine le_of_tendsto d ?_
    filter_upwards [Ioo_mem_nhdsLT (show ψ₁ - ψ₂ < (0 : ℝ) by linarith [h.1])] with t ht
    have := h.between ha hb (ψ := ψ₂ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [h2, sub_self, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht.2.le) (by linarith)

/-- `P - M(ψ) = (⟨P, e'(ψ)⟩ - H'(ψ)) e'(ψ)` for a point `P` of the tangent. -/
theorem dist_contact {ψ : ℝ} (h : u P ψ = H a b ψ) :
    dist P (M a b ψ) = |u' P ψ - H₁ a b ψ| := by
  rw [dist_eq_norm, ← norm_smul_e' _ ψ]
  congr 1
  have hs := sin_sq_add_cos_sq ψ
  unfold u at h
  ext i
  fin_cases i
  · change P 0 - (H a b ψ * cos ψ + H₁ a b ψ * -sin ψ) = (u' P ψ - H₁ a b ψ) * -sin ψ
    rw [← h, u']; linear_combination (-P 0) * hs
  · change P 1 - (H a b ψ * sin ψ + H₁ a b ψ * cos ψ) = (u' P ψ - H₁ a b ψ) * cos ψ
    rw [← h, u']; linear_combination (-P 1) * hs

end contact

theorem periodic (a b ψ : ℝ) :
    H a b (ψ + 2 * π) = H a b ψ ∧ H₁ a b (ψ + 2 * π) = H₁ a b ψ := by
  simp only [H₁, H, cos_add_two_pi, sin_add_two_pi, and_self]

theorem continuous_H (ha : 0 < a) (hb : 0 < b) : Continuous (H a b) :=
  continuous_iff_continuousAt.2 fun ψ => (hasDerivAt_H ha hb ψ).continuousAt

theorem continuous_H₂ (ha : 0 < a) (hb : 0 < b) : Continuous (H₂ a b) := by
  have h := continuous_H ha hb
  exact (continuous_const.div (h.pow 3) fun ψ => (pow_pos (H_pos ha hb ψ) 3).ne').sub h

/-- The formula of step 2 for the length of the string. -/
noncomputable def Λ (a b : ℝ) (P : Plane) (ψ₁ ψ₂ : ℝ) : ℝ :=
  u' P ψ₁ - u' P ψ₂ + ∫ ψ in ψ₂..ψ₁ + 2 * π, H a b ψ

/-- Step 2. The two free parts and the arc have the length `Λ` together. -/
theorem step_two (ha : 0 < a) (hb : 0 < b) {P : Plane} {ψ₁ ψ₂ : ℝ}
    (h : Contact a b P ψ₁ ψ₂) :
    dist P (M a b ψ₁) + dist P (M a b ψ₂) + ∫ ψ in ψ₂..ψ₁ + 2 * π, ‖deriv (M a b) ψ‖ =
      Λ a b P ψ₁ ψ₂ := by
  obtain ⟨h1, h2⟩ := h.eq ha hb
  obtain ⟨s1, s2⟩ := h.slopes ha hb
  have c := continuous_H ha hb
  have c2 := continuous_H₂ ha hb
  have arc : ∫ ψ in ψ₂..ψ₁ + 2 * π, ‖deriv (M a b) ψ‖ =
      (∫ ψ in ψ₂..ψ₁ + 2 * π, H a b ψ) + (H₁ a b ψ₁ - H₁ a b ψ₂) := by
    simp only [speed ha hb]
    rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ψ _ => hasDerivAt_H₁ ha hb ψ)
        (c2.intervalIntegrable _ _), (periodic a b ψ₁).2]
  rw [dist_contact h1, dist_contact h2, abs_of_nonneg s1, abs_of_nonpos s2, arc, Λ]
  ring

/-- Step 2. The two points of contact are different, and there are no others. -/
theorem contact_points (ha : 0 < a) (hb : 0 < b) {P : Plane} {ψ₁ ψ₂ : ℝ}
    (h : Contact a b P ψ₁ ψ₂) :
    M a b ψ₁ ≠ M a b ψ₂ ∧
      (∀ χ, P ∈ tangent a b (M a b χ) → M a b χ = M a b ψ₁ ∨ M a b χ = M a b ψ₂) ∧
      {X | X ∈ ellipse a b ∧ P ∈ tangent a b X} = {M a b ψ₁, M a b ψ₂} := by
  have two (χ) (hχ : P ∈ tangent a b (M a b χ)) :
      M a b χ = M a b ψ₁ ∨ M a b χ = M a b ψ₂ := by
    have hu : u P χ = H a b χ := (mem_tangent ha hb _ _).1 hχ
    obtain ⟨k, hk, hB⟩ := h.form ha hb
    have h0 := hB χ
    rw [B_self, hu, sub_self, eq_comm, mul_eq_zero, or_iff_right hk.ne, mul_eq_zero] at h0
    have same {ψ : ℝ} (hψ : u P ψ = H a b ψ) (hs : sin (χ - ψ) = 0) :
        M a b χ = M a b ψ := by
      rw [M_congr ha hb]
      have e1 : cos χ = cos (χ - ψ) * cos ψ := by
        conv_lhs => rw [show χ = χ - ψ + ψ by ring, cos_add, hs]
        ring
      have e2 : sin χ = cos (χ - ψ) * sin ψ := by
        conv_lhs => rw [show χ = χ - ψ + ψ by ring, sin_add, hs]
        ring
      refine same_direction ?_ e1 e2
      have e3 : H a b χ = cos (χ - ψ) * H a b ψ := by
        rw [← hu, ← hψ, u, u]; linear_combination P 0 * e1 + P 1 * e2
      exact (mul_pos_iff_of_pos_right (H_pos ha hb ψ)).1 (by rw [← e3]; exact H_pos ha hb χ)
    exact h0.imp (same (h.eq ha hb).1) (same (h.eq ha hb).2)
  refine ⟨fun e => ?_, two, ?_⟩
  · obtain ⟨e1, e2⟩ := (M_congr ha hb).1 e
    have := h.sin_pos
    rw [sin_sub, e1, e2] at this
    linarith
  · ext X
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨χ, rfl⟩ := M_surj ha hb h1
      exact two χ h2
    · rintro (rfl | rfl)
      · exact ⟨M_mem ha hb _, h.2.2.1⟩
      · exact ⟨M_mem ha hb _, h.2.2.2⟩

/-- `⟨M(χ), e(ψ)⟩` is less than `H(ψ)` for another direction `χ`. -/
theorem M_inside (ha : 0 < a) (hb : 0 < b) (ψ χ : ℝ) :
    u (M a b χ) ψ ≤ H a b ψ ∧ (sin (χ - ψ) ≠ 0 → u (M a b χ) ψ < H a b ψ) := by
  have hH := H_pos ha hb χ
  have e : u (M a b χ) ψ =
      (a ^ 2 * (cos ψ * cos χ) + b ^ 2 * (sin ψ * sin χ)) / H a b χ := by
    rw [M_eq ha hb]
    change a ^ 2 * cos χ / H a b χ * cos ψ + b ^ 2 * sin χ / H a b χ * sin ψ = _
    field_simp
  have strict (h : sin (χ - ψ) ≠ 0) : u (M a b χ) ψ < H a b ψ := by
    rw [e, div_lt_iff₀ hH]; exact cauchy ha hb h
  refine ⟨?_, strict⟩
  rw [e, div_le_iff₀ hH]
  apply le_of_sq_le_sq _ (mul_pos (H_pos ha hb ψ) hH).le
  rw [mul_pow, H_sq, H_sq]
  nlinarith [sq_nonneg (a * b * (cos ψ * sin χ - sin ψ * cos χ))]

/-- The line through the two points of contact: the points `M(ψ)` with `⟨P, e(ψ)⟩ ≥ H(ψ)`
are on the side of `P`. -/
theorem chord (ha : 0 < a) (hb : 0 < b) (P : Plane) (ψ : ℝ) :
    Reflection.h a b P (M a b ψ) = u P ψ / H a b ψ := by
  have hH := H_pos ha hb ψ
  rw [Reflection.h, M_eq ha hb]
  change P 0 * (a ^ 2 * cos ψ / H a b ψ) / a ^ 2 + P 1 * (b ^ 2 * sin ψ / H a b ψ) / b ^ 2 = _
  rw [u]; field_simp

/-- A combination with coefficients `≥ 0` and the sum `1` is in the triangle. -/
theorem mem_triangle {X Y Z : Plane} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h : α + β + γ = 1) : α • X + β • Y + γ • Z ∈ convexHull ℝ {X, Y, Z} := by
  have mem {W} (hW : W ∈ ({X, Y, Z} : Set Plane)) := subset_convexHull ℝ _ hW
  have := (convex_convexHull ℝ ({X, Y, Z} : Set Plane)).sum_mem
    (t := Finset.univ) (w := ![α, β, γ]) (z := ![X, Y, Z])
    (by intro i _; fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three] using h)
    (by intro i _; fin_cases i <;> exact mem (by simp))
  simpa [Fin.sum_univ_three] using this

/-- Step 2. The arc between `ψ₁` and `ψ₂` is in the triangle, and the other arc is not. -/
theorem arcs (ha : 0 < a) (hb : 0 < b) {P : Plane} {ψ₁ ψ₂ : ℝ} (h : Contact a b P ψ₁ ψ₂) :
    (∀ ψ ∈ Icc ψ₁ ψ₂, M a b ψ ∈ convexHull ℝ {P, M a b ψ₁, M a b ψ₂}) ∧
      ∀ ψ ∈ Ioo ψ₂ (ψ₁ + 2 * π), M a b ψ ∉ convexHull ℝ {P, M a b ψ₁, M a b ψ₂} := by
  obtain ⟨h1, h2⟩ := h.eq ha hb
  have p1 := H_pos ha hb ψ₁
  have p2 := H_pos ha hb ψ₂
  have hs := h.sin_pos
  have c1 : Reflection.h a b P (M a b ψ₁) = 1 := by rw [chord ha hb, h1, div_self p1.ne']
  have c2 : Reflection.h a b P (M a b ψ₂) = 1 := by rw [chord ha hb, h2, div_self p2.ne']
  -- `P` is outside of `D`
  have cP : 1 < Reflection.h a b P P := by
    have ne : P ≠ M a b ψ₁ := by
      rintro e
      have := (M_inside ha hb ψ₂ ψ₁).2 (by
        rw [← neg_sub ψ₂ ψ₁, sin_neg]; exact neg_ne_zero.2 hs.ne')
      rw [← e, h2] at this
      exact lt_irrefl _ this
    have := Reflection.step_one ha hb (M_mem ha hb ψ₁) h.2.2.1 ne
    rw [Reflection.q] at this
    rw [Reflection.h]; convert this using 2 <;> ring
  constructor
  · intro ψ hψ
    -- barycentric coordinates from the distances to the three sides
    set X := M a b ψ
    have f1 : 0 ≤ H a b ψ₁ - u X ψ₁ := sub_nonneg.2 (M_inside ha hb ψ₁ ψ).1
    have f2 : 0 ≤ H a b ψ₂ - u X ψ₂ := sub_nonneg.2 (M_inside ha hb ψ₂ ψ).1
    have g1 : 0 < H a b ψ₁ - u (M a b ψ₂) ψ₁ :=
      sub_pos.2 ((M_inside ha hb ψ₁ ψ₂).2 hs.ne')
    have g2 : 0 < H a b ψ₂ - u (M a b ψ₁) ψ₂ := sub_pos.2 ((M_inside ha hb ψ₂ ψ₁).2 (by
      rw [← neg_sub ψ₂ ψ₁, sin_neg]; exact neg_ne_zero.2 hs.ne'))
    have m1 : u (M a b ψ₁) ψ₁ = H a b ψ₁ :=
      (mem_tangent ha hb _ _).1 (Reflection.self_mem (M_mem ha hb ψ₁))
    have m2 : u (M a b ψ₂) ψ₂ = H a b ψ₂ :=
      (mem_tangent ha hb _ _).1 (Reflection.self_mem (M_mem ha hb ψ₂))
    obtain ⟨β, β0, eβ⟩ : ∃ β, 0 ≤ β ∧
        β * (H a b ψ₂ - u (M a b ψ₁) ψ₂) = H a b ψ₂ - u X ψ₂ :=
      ⟨_, div_nonneg f2 g2.le, div_mul_cancel₀ _ g2.ne'⟩
    obtain ⟨γ, γ0, eγ⟩ : ∃ γ, 0 ≤ γ ∧
        γ * (H a b ψ₁ - u (M a b ψ₂) ψ₁) = H a b ψ₁ - u X ψ₁ :=
      ⟨_, div_nonneg f1 g1.le, div_mul_cancel₀ _ g1.ne'⟩
    have comb : X = (1 - β - γ) • P + β • M a b ψ₁ + γ • M a b ψ₂ := by
      have lin (ψ) : u ((1 - β - γ) • P + β • M a b ψ₁ + γ • M a b ψ₂) ψ =
          (1 - β - γ) * u P ψ + β * u (M a b ψ₁) ψ + γ * u (M a b ψ₂) ψ := by
        simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      set Z := (1 - β - γ) • P + β • M a b ψ₁ + γ • M a b ψ₂
      have z1 : u X ψ₁ = u Z ψ₁ := by rw [lin, h1, m1]; linear_combination eγ
      have z2 : u X ψ₂ = u Z ψ₂ := by rw [lin, h2, m2]; linear_combination eβ
      unfold u at z1 z2
      rw [sin_sub] at hs
      ext i
      fin_cases i
      · refine mul_left_cancel₀ hs.ne' ?_
        change _ * X 0 = _ * Z 0
        linear_combination sin ψ₂ * z1 - sin ψ₁ * z2
      · refine mul_left_cancel₀ hs.ne' ?_
        change _ * X 1 = _ * Z 1
        linear_combination cos ψ₁ * z2 - cos ψ₂ * z1
    have α0 : 0 ≤ 1 - β - γ := by
      have side : 1 ≤ Reflection.h a b P X := by
        rw [chord ha hb, le_div_iff₀ (H_pos ha hb ψ), one_mul]
        rcases eq_or_lt_of_le hψ.1 with e | e
        · rw [← e, h1]
        rcases eq_or_lt_of_le hψ.2 with e' | e'
        · rw [e', h2]
        exact (h.between ha hb ⟨e, e'⟩).le
      have : Reflection.h a b P X = (1 - β - γ) * Reflection.h a b P P +
          β * Reflection.h a b P (M a b ψ₁) + γ * Reflection.h a b P (M a b ψ₂) := by
        conv_lhs => rw [comb]
        simp only [Reflection.h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, c1, c2] at side
      by_contra hneg
      push Not at hneg
      nlinarith
    rw [comb]
    exact mem_triangle α0 β0 γ0 (by ring)
  · intro ψ hψ hmem
    have half : Convex ℝ {X : Plane | 1 ≤ Reflection.h a b P X} := by
      intro X hX Y hY s t hs ht hst
      have hX : 1 ≤ Reflection.h a b P X := hX
      have hY : 1 ≤ Reflection.h a b P Y := hY
      have : Reflection.h a b P (s • X + t • Y) =
          s * Reflection.h a b P X + t * Reflection.h a b P Y := by
        simp only [Reflection.h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      change 1 ≤ Reflection.h a b P (s • X + t • Y)
      rw [this]; nlinarith
    have : 1 ≤ Reflection.h a b P (M a b ψ) := by
      refine convexHull_min ?_ half hmem
      rintro X (rfl | rfl | rfl)
      · exact cP.le
      · exact c1.ge
      · exact c2.ge
    rw [chord ha hb, le_div_iff₀ (H_pos ha hb ψ), one_mul] at this
    exact absurd (h.outside ha hb hψ) this.not_gt

/-! ### Step 3: the normal of the outer ellipse bisects -/

variable {l : ℝ}

/-- Step 3. For `P` on the outer ellipse the normal vector `N` is a positive multiple of
`e(m)` with `m = (ψ₁+ψ₂)/2`. -/
theorem step_three (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) {P : Plane} {ψ₁ ψ₂ : ℝ}
    (hP : P 0 ^ 2 / (a ^ 2 + l) + P 1 ^ 2 / (b ^ 2 + l) = 1) (h : Contact a b P ψ₁ ψ₂) :
    ∃ ρ > 0, P 0 / (a ^ 2 + l) = ρ * cos ((ψ₁ + ψ₂) / 2) ∧
      P 1 / (b ^ 2 + l) = ρ * sin ((ψ₁ + ψ₂) / 2) := by
  set m := (ψ₁ + ψ₂) / 2 with hm
  set δ := (ψ₂ - ψ₁) / 2 with hδ
  have δ0 : 0 < δ := by linarith [h.1]
  have δ1 : δ < π / 2 := by linarith [h.2.1]
  have C0 : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith, δ1⟩
  have S0 : 0 < sin δ := sin_pos_of_pos_of_lt_pi δ0 (by linarith)
  have e1 : ψ₁ = m - δ := by rw [hm, hδ]; ring
  have e2 : ψ₂ = m + δ := by rw [hm, hδ]; ring
  obtain ⟨h1, h2⟩ := h.eq ha hb
  obtain ⟨k, hk, hB⟩ := h.form ha hb
  -- the value of the form at `m + π/2` is negative
  have neg : B a b P (m + π / 2) (m + π / 2) < 0 := by
    rw [hB, show m + π / 2 - ψ₁ = δ + π / 2 by rw [e1]; ring,
      show m + π / 2 - ψ₂ = π / 2 - δ by rw [e2]; ring, sin_add_pi_div_two, sin_pi_div_two_sub]
    exact mul_neg_of_neg_of_pos hk (mul_pos C0 C0)
  -- `m` and `m + π/2` are the directions of eigenvectors
  have diag : B a b P m (m + π / 2) = 0 := by
    have b1 : B a b P ψ₁ ψ₁ = 0 := by rw [B_self, h1, sub_self]
    have b2 : B a b P ψ₂ ψ₂ = 0 := by rw [B_self, h2, sub_self]
    rw [e1, B, u, cos_sub, sin_sub] at b1
    rw [e2, B, u, cos_add, sin_add] at b2
    have : 4 * (sin δ * cos δ) * B a b P m (m + π / 2) = 0 := by
      rw [B, u, u, cos_add_pi_div_two, sin_add_pi_div_two]
      linear_combination b2 - b1
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have um := h.between ha hb (ψ := m) ⟨by linarith, by linarith⟩
  have um0 := (H_pos ha hb m).trans um
  rw [B, u, cos_add_pi_div_two, sin_add_pi_div_two] at neg
  rw [B, u, u, cos_add_pi_div_two, sin_add_pi_div_two] at diag
  have a0 : a ^ 2 + l ≠ 0 := by positivity
  have b0 : b ^ 2 + l ≠ 0 := by positivity
  set N₀ := P 0 / (a ^ 2 + l) with hN₀
  set N₁ := P 1 / (b ^ 2 + l) with hN₁
  have p0 : P 0 = (a ^ 2 + l) * N₀ := by rw [hN₀]; field_simp
  have p1 : P 1 = (b ^ 2 + l) * N₁ := by rw [hN₁]; field_simp
  have hPN : P 0 * N₀ + P 1 * N₁ = 1 := by rw [← hP, hN₀, hN₁]; ring
  have hs := sin_sq_add_cos_sq m
  -- `N` is an eigenvector with the eigenvalue `l > 0`
  have eigen : (-N₀ * sin m + N₁ * cos m) * ((P 0 * -sin m + P 1 * cos m) *
      (P 0 * -sin m + P 1 * cos m) - (a ^ 2 * (-sin m * -sin m) + b ^ 2 * (cos m * cos m))) =
      l * (-N₀ * sin m + N₁ * cos m) := by
    linear_combination (-(N₀ * cos m + N₁ * sin m)) * diag +
      ((P 0 * -sin m + P 1 * cos m) * (P 0 * N₀ + P 1 * N₁) + a ^ 2 * N₀ * sin m -
        b ^ 2 * N₁ * cos m) * hs + (P 0 * -sin m + P 1 * cos m) * hPN - sin m * p0 + cos m * p1
  have q0 : -N₀ * sin m + N₁ * cos m = 0 := by
    by_contra hq
    rw [mul_comm] at eigen
    have := mul_right_cancel₀ hq eigen
    linarith
  refine ⟨N₀ * cos m + N₁ * sin m, ?_, ?_, ?_⟩
  · have : (N₀ * cos m + N₁ * sin m) * u P m = 1 := by
      rw [u]
      linear_combination hPN + (P 0 * N₀ + P 1 * N₁) * hs -
        (P 0 * -sin m + P 1 * cos m) * q0
    exact (mul_pos_iff_of_pos_right um0).1 (by rw [this]; exact one_pos)
  · linear_combination (-N₀) * hs - sin m * q0
  · linear_combination (-N₁) * hs + cos m * q0

/-! ### Step 4: the length does not change -/

/-- The point `P(t)` of the outer ellipse. -/
noncomputable def P (a b l t : ℝ) : Plane := !₂[√(a ^ 2 + l) * cos t, √(b ^ 2 + l) * sin t]

theorem P_mem (hl : 0 < l) (a b t : ℝ) :
    P a b l t 0 ^ 2 / (a ^ 2 + l) + P a b l t 1 ^ 2 / (b ^ 2 + l) = 1 := by
  change (√(a ^ 2 + l) * cos t) ^ 2 / (a ^ 2 + l) + (√(b ^ 2 + l) * sin t) ^ 2 / (b ^ 2 + l) = 1
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have := cos_sq_add_sin_sq t
  field_simp
  exact this

theorem P_surj (hl : 0 < l) {X : Plane} (hX : X ∈ ellipse √(a ^ 2 + l) √(b ^ 2 + l)) :
    ∃ t, P a b l t = X := by
  have hX : X 0 ^ 2 / √(a ^ 2 + l) ^ 2 + X 1 ^ 2 / √(b ^ 2 + l) ^ 2 = 1 := hX
  rw [← div_pow, ← div_pow] at hX
  have hA : 0 < √(a ^ 2 + l) := sqrt_pos.2 (by positivity)
  have hB : 0 < √(b ^ 2 + l) := sqrt_pos.2 (by positivity)
  obtain ⟨t, h1, h2⟩ := direction (by rw [hX]; exact one_pos)
  rw [hX, sqrt_one, one_mul] at h1 h2
  refine ⟨t, ?_⟩
  ext i
  fin_cases i
  · change √(a ^ 2 + l) * cos t = X 0
    rw [← h1]; field_simp
  · change √(b ^ 2 + l) * sin t = X 1
    rw [← h2]; field_simp

/-- Step 4. If `ψ₁` and `ψ₂` are differentiable functions of `t`, the derivative of `Λ` is
`0`. -/
theorem step_four (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) {ψ₁ ψ₂ : ℝ → ℝ} {t d₁ d₂ : ℝ}
    (h₁ : HasDerivAt ψ₁ d₁ t) (h₂ : HasDerivAt ψ₂ d₂ t)
    (h : Contact a b (P a b l t) (ψ₁ t) (ψ₂ t)) :
    HasDerivAt (fun t => Λ a b (P a b l t) (ψ₁ t) (ψ₂ t)) 0 t := by
  have c := continuous_H ha hb
  obtain ⟨u1, u2⟩ := h.eq ha hb
  -- the derivative of `⟨P, e'(ψ)⟩`
  have du {ψ : ℝ → ℝ} {d : ℝ} (hψ : HasDerivAt ψ d t) :
      HasDerivAt (fun t => u' (P a b l t) (ψ t))
        ((√(a ^ 2 + l) * -sin t * -sin (ψ t) + √(b ^ 2 + l) * cos t * cos (ψ t)) -
          u (P a b l t) (ψ t) * d) t := by
    have h := (((hasDerivAt_cos t).const_mul √(a ^ 2 + l)).fun_mul hψ.sin.fun_neg).fun_add
      (((hasDerivAt_sin t).const_mul √(b ^ 2 + l)).fun_mul hψ.cos)
    refine h.congr_deriv ?_
    change _ = _ - (√(a ^ 2 + l) * cos t * cos (ψ t) + √(b ^ 2 + l) * sin t * sin (ψ t)) * d
    ring
  -- the derivative of the integral with respect to its limits
  obtain ⟨F, dF, hF⟩ : ∃ F : ℝ → ℝ, (∀ x, HasDerivAt F (H a b x) x) ∧
      ∀ x y, ∫ ψ in x..y, H a b ψ = F y - F x :=
    ⟨fun x => ∫ ψ in (0 : ℝ)..x, H a b ψ,
      fun x => intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
        (c.stronglyMeasurableAtFilter _ _) c.continuousAt,
      fun x y => (intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _)
        (c.intervalIntegrable _ _)).symm⟩
  have dI : HasDerivAt (fun t => ∫ ψ in ψ₂ t..ψ₁ t + 2 * π, H a b ψ)
      (H a b (ψ₁ t) * d₁ - H a b (ψ₂ t) * d₂) t := by
    simp only [hF]
    have k1 : HasDerivAt (fun t => F (ψ₁ t + 2 * π)) (H a b (ψ₁ t + 2 * π) * d₁) t :=
      (dF _).comp t (h₁.add_const (2 * π))
    have k2 : HasDerivAt (fun t => F (ψ₂ t)) (H a b (ψ₂ t) * d₂) t := (dF _).comp t h₂
    rw [(periodic a b _).1] at k1
    exact k1.fun_sub k2
  refine (((du h₁).fun_sub (du h₂)).fun_add dI).congr_deriv ?_
  -- only the motion of `P` remains, and it is orthogonal to `e(m)`
  rw [u1, u2]
  obtain ⟨ρ, ρ0, n0, n1⟩ := step_three ha hb hl (P_mem hl a b t) h
  set m := (ψ₁ t + ψ₂ t) / 2 with hm
  set δ := (ψ₂ t - ψ₁ t) / 2 with hδ
  have e1 : ψ₁ t = m - δ := by rw [hm, hδ]; ring
  have e2 : ψ₂ t = m + δ := by rw [hm, hδ]; ring
  have motion : √(a ^ 2 + l) * -sin t * cos m + √(b ^ 2 + l) * cos t * sin m = 0 := by
    have a2 : √(a ^ 2 + l) ^ 2 = a ^ 2 + l := sq_sqrt (by positivity)
    have b2 : √(b ^ 2 + l) ^ 2 = b ^ 2 + l := sq_sqrt (by positivity)
    have a0 : 0 < √(a ^ 2 + l) := sqrt_pos.2 (by positivity)
    have b0 : 0 < √(b ^ 2 + l) := sqrt_pos.2 (by positivity)
    have n0 : √(a ^ 2 + l) * cos t / (a ^ 2 + l) = ρ * cos m := n0
    have n1 : √(b ^ 2 + l) * sin t / (b ^ 2 + l) = ρ * sin m := n1
    have n0' : cos t = √(a ^ 2 + l) * (ρ * cos m) := by
      rw [← n0]; field_simp; rw [a2]
    have n1' : sin t = √(b ^ 2 + l) * (ρ * sin m) := by
      rw [← n1]; field_simp; rw [b2]
    rw [n0', n1']; ring
  have bis : (√(a ^ 2 + l) * -sin t * -sin (ψ₁ t) + √(b ^ 2 + l) * cos t * cos (ψ₁ t)) -
      (√(a ^ 2 + l) * -sin t * -sin (ψ₂ t) + √(b ^ 2 + l) * cos t * cos (ψ₂ t)) =
      2 * sin δ * (√(a ^ 2 + l) * -sin t * cos m + √(b ^ 2 + l) * cos t * sin m) := by
    rw [e1, e2, sin_sub, sin_add, cos_sub, cos_add]; ring
  rw [motion, mul_zero] at bis
  linear_combination bis

/-! ### The two directions as differentiable functions -/

/-- The direction of the normal `N` at `P(t)`. -/
noncomputable def mid (a b l t : ℝ) : ℝ :=
  t + arctan ((√(a ^ 2 + l) - √(b ^ 2 + l)) * (sin t * cos t) /
    (√(b ^ 2 + l) * cos t ^ 2 + √(a ^ 2 + l) * sin t ^ 2))

/-- Half of the angle between the two normals. -/
noncomputable def half (a b l t : ℝ) : ℝ :=
  arctan (√l / √(a ^ 2 * sin t ^ 2 + b ^ 2 * cos t ^ 2))

theorem weights_pos {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (t : ℝ) :
    0 < v * cos t ^ 2 + w * sin t ^ 2 := by
  by_cases h : cos t = 0
  · have : sin t ^ 2 = 1 := by rw [sin_sq, h]; ring
    rw [h, this]; positivity
  · positivity

/-- An inequality for the sign of `⟨P, e(ψ)⟩`. -/
theorem bound {α β l x y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hl : 0 < l) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : x + y = 1) :
    l * (x * y * (α - β) ^ 2) < (α + l) * (β + l) * (α * x + β * y) := by
  have hJ : 0 < α * x + β * y := by
    rcases eq_or_lt_of_le hx with e | e
    · rw [← e, zero_add] at h; rw [← e, h]; linarith
    · have := mul_pos hα e; have := mul_nonneg hβ.le hy; linarith
  have k : (α * x + β * y) * (α + β) - x * y * (α - β) ^ 2 =
      (α * x) ^ 2 + (β * y) ^ 2 + α * β * (x + y) + 2 * (x * y) * (α * β) := by
    obtain rfl : y = 1 - x := by linarith
    ring
  have k0 : 0 ≤ (α * x + β * y) * (α + β) - x * y * (α - β) ^ 2 := by
    rw [k, h]; positivity
  have k1 : 0 < (α * β + l * l) * (α * x + β * y) := by positivity
  nlinarith [mul_nonneg hl.le k0]

/-- The identity behind `⟨P, e(ψ)⟩² = H(ψ)²`. -/
theorem square {α β l x y T : ℝ} (h : x + y = 1) (hT : T * (α * x + β * y) = l) :
    (α + l) * (β + l) - α * (β + l) * y - β * (α + l) * x -
      T * (α * (α + l) * x + β * (β + l) * y - x * y * (α - β) ^ 2) = 0 := by
  obtain rfl : x = 1 - y := by linarith
  linear_combination (-((β + l) * y + (α + l) * (1 - y))) * hT

/-- A direction with `tan(ψ - m) = τ`, `τ²(a² sin² t + b² cos² t) = l`, is the normal direction
of a tangent through `P(t)`. -/
theorem tangent_direction (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (t : ℝ) {τ : ℝ}
    (hτ : τ ^ 2 * (a ^ 2 * sin t ^ 2 + b ^ 2 * cos t ^ 2) = l) :
    P a b l t ∈ tangent a b (M a b (mid a b l t + arctan τ)) := by
  rw [mem_tangent ha hb]
  change √(a ^ 2 + l) * cos t * _ + √(b ^ 2 + l) * sin t * _ = _
  have a2 : √(a ^ 2 + l) ^ 2 = a ^ 2 + l := sq_sqrt (by positivity)
  have b2 : √(b ^ 2 + l) ^ 2 = b ^ 2 + l := sq_sqrt (by positivity)
  have a0 : 0 < √(a ^ 2 + l) := sqrt_pos.2 (by positivity)
  have b0 : 0 < √(b ^ 2 + l) := sqrt_pos.2 (by positivity)
  have hs := sin_sq_add_cos_sq t
  have hD := weights_pos b0 a0 t
  unfold mid
  set A := √(a ^ 2 + l)
  set B := √(b ^ 2 + l)
  set D := B * cos t ^ 2 + A * sin t ^ 2 with hDdef
  set g := (A - B) * (sin t * cos t) / D with hg
  have gD : g * D = (A - B) * (sin t * cos t) := div_mul_cancel₀ _ hD.ne'
  have w0 : 0 < 1 / √(1 + g ^ 2) := by positivity
  have z0 : 0 < 1 / √(1 + τ ^ 2) := by positivity
  -- `e(m)` is a positive multiple of `(B cos t, A sin t)`
  obtain ⟨R, R0, c1, s1⟩ : ∃ R > 0, cos (t + arctan g) = R * (B * cos t) ∧
      sin (t + arctan g) = R * (A * sin t) := by
    refine ⟨1 / √(1 + g ^ 2) / D, by positivity, ?_, ?_⟩
    · rw [cos_add, cos_arctan, sin_arctan]
      have : (cos t - sin t * g) * D = B * cos t := by
        rw [sub_mul, mul_assoc, gD, hDdef]; linear_combination B * cos t * hs
      rw [← this]; field_simp
    · rw [sin_add, cos_arctan, sin_arctan]
      have : (sin t + cos t * g) * D = A * sin t := by
        rw [add_mul, mul_assoc, gD, hDdef]; linear_combination A * sin t * hs
      rw [← this]; field_simp
  obtain ⟨z, z0, c2, s2⟩ : ∃ z > 0, cos (arctan τ) = z ∧ sin (arctan τ) = z * τ :=
    ⟨_, z0, cos_arctan τ, by rw [sin_arctan]; ring⟩
  have cm : cos (t + arctan g + arctan τ) = z * R * (B * cos t - τ * (A * sin t)) := by
    rw [cos_add, c1, s1, c2, s2]; ring
  have sm : sin (t + arctan g + arctan τ) = z * R * (A * sin t + τ * (B * cos t)) := by
    rw [sin_add, c1, s1, c2, s2]; ring
  have value : A * cos t * cos (t + arctan g + arctan τ) +
      B * sin t * sin (t + arctan g + arctan τ) =
      z * R * (A * B - τ * (sin t * cos t) * (a ^ 2 - b ^ 2)) := by
    rw [cm, sm]
    linear_combination z * R * A * B * hs - z * R * τ * sin t * cos t * (a2 - b2)
  -- the value is positive
  have pos : 0 < A * B - τ * (sin t * cos t) * (a ^ 2 - b ^ 2) := by
    rw [sub_pos]
    apply lt_of_pow_lt_pow_left₀ 2 (mul_pos a0 b0).le
    have hJ : 0 < a ^ 2 * sin t ^ 2 + b ^ 2 * cos t ^ 2 := by
      have := weights_pos (pow_pos hb 2) (pow_pos ha 2) t; linarith
    refine lt_of_mul_lt_mul_right ?_ hJ.le
    rw [mul_pow A B, a2, b2]
    have e : (τ * (sin t * cos t) * (a ^ 2 - b ^ 2)) ^ 2 *
        (a ^ 2 * sin t ^ 2 + b ^ 2 * cos t ^ 2) =
        l * (sin t ^ 2 * cos t ^ 2 * (a ^ 2 - b ^ 2) ^ 2) := by
      rw [← hτ]; ring
    rw [e]
    exact bound (pow_pos ha 2) (pow_pos hb 2) hl (sq_nonneg _) (sq_nonneg _) hs
  have key : (A * B - τ * (sin t * cos t) * (a ^ 2 - b ^ 2)) ^ 2 =
      a ^ 2 * (B * cos t - τ * (A * sin t)) ^ 2 + b ^ 2 * (A * sin t + τ * (B * cos t)) ^ 2 := by
    have h := square (α := a ^ 2) (β := b ^ 2) hs hτ
    rw [← a2, ← b2] at h
    linear_combination h
  rw [value, H, eq_comm, cm, sm, ← sqrt_sq (mul_pos (mul_pos z0 R0) pos).le]
  congr 1
  linear_combination -(z * R) ^ 2 * key

theorem contact_P (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (t : ℝ) :
    Contact a b (P a b l t) (mid a b l t - half a b l t) (mid a b l t + half a b l t) := by
  have hJ : 0 < a ^ 2 * sin t ^ 2 + b ^ 2 * cos t ^ 2 := by
    have := weights_pos (pow_pos hb 2) (pow_pos ha 2) t; linarith
  have h0 : 0 < half a b l t := arctan_pos.2 (div_pos (sqrt_pos.2 hl) (sqrt_pos.2 hJ))
  have h1 : half a b l t < π / 2 := arctan_lt_pi_div_two _
  have hτ : (√l / √(a ^ 2 * sin t ^ 2 + b ^ 2 * cos t ^ 2)) ^ 2 *
      (a ^ 2 * sin t ^ 2 + b ^ 2 * cos t ^ 2) = l := by
    rw [div_pow, sq_sqrt hl.le, sq_sqrt hJ.le, div_mul_cancel₀ _ hJ.ne']
  refine ⟨by linarith, by linarith, ?_, tangent_direction ha hb hl t hτ⟩
  have := tangent_direction ha hb hl t (τ := -(√l / √(a ^ 2 * sin t ^ 2 + b ^ 2 * cos t ^ 2)))
    (by rw [neg_sq]; exact hτ)
  rwa [arctan_neg, ← sub_eq_add_neg] at this

theorem differentiable_mid (hl : 0 < l) : Differentiable ℝ (mid a b l) := by
  have a0 : 0 < √(a ^ 2 + l) := sqrt_pos.2 (by positivity)
  have b0 : 0 < √(b ^ 2 + l) := sqrt_pos.2 (by positivity)
  intro t
  have := (weights_pos b0 a0 t).ne'
  refine differentiableAt_id.fun_add (DifferentiableAt.arctan ?_)
  fun_prop (disch := assumption)

theorem differentiable_half (ha : 0 < a) (hb : 0 < b) : Differentiable ℝ (half a b l) := by
  intro t
  have hJ : 0 < a ^ 2 * sin t ^ 2 + b ^ 2 * cos t ^ 2 := by
    have := weights_pos (pow_pos hb 2) (pow_pos ha 2) t; linarith
  have h1 := hJ.ne'
  have h2 := (sqrt_pos.2 hJ).ne'
  refine DifferentiableAt.arctan ?_
  fun_prop (disch := assumption)

/-- The directions are determined up to a common multiple of `2π`, so `Λ` is a function of
`P`. -/
theorem Λ_unique (ha : 0 < a) (hb : 0 < b) {P : Plane} {ψ₁ ψ₂ χ₁ χ₂ : ℝ}
    (h : Contact a b P ψ₁ ψ₂) (h' : Contact a b P χ₁ χ₂) :
    Λ a b P χ₁ χ₂ = Λ a b P ψ₁ ψ₂ := by
  have two := (contact_points ha hb h).2.1
  have hs := h.sin_pos
  have hs' := h'.sin_pos
  rw [sin_sub] at hs hs'
  have lift {ψ χ : ℝ} (e : M a b χ = M a b ψ) : ∃ k : ℤ, χ = ψ + k * (2 * π) := by
    obtain ⟨e1, e2⟩ := (M_congr ha hb).1 e
    obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj e1 e2)
    exact ⟨k, by linarith⟩
  rcases two χ₁ h'.2.2.1 with e1 | e1 <;> rcases two χ₂ h'.2.2.2 with e2 | e2
  · obtain ⟨c1, s1⟩ := (M_congr ha hb).1 e1
    obtain ⟨c2, s2⟩ := (M_congr ha hb).1 e2
    rw [c1, s1, c2, s2] at hs'; linarith
  · obtain ⟨j, rfl⟩ := lift e1
    obtain ⟨k, rfl⟩ := lift e2
    have hp := pi_pos
    have jk : j = k := by
      have l1 : (-1 : ℝ) < k - j := by nlinarith [h.1, h.2.1, h'.1, h'.2.1]
      have l2 : (k : ℝ) - j < 1 := by nlinarith [h.1, h.2.1, h'.1, h'.2.1]
      have l1' : (-1 : ℤ) < k - j := by exact_mod_cast l1
      have l2' : k - j < (1 : ℤ) := by exact_mod_cast l2
      omega
    subst jk
    have per : Function.Periodic (H a b) (2 * π) := fun ψ => (periodic a b ψ).1
    unfold Λ u'
    rw [show ψ₁ + j * (2 * π) + 2 * π = ψ₁ + 2 * π + j * (2 * π) by ring,
      ← intervalIntegral.integral_comp_add_right]
    simp only [cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, (per.int_mul j) _]
  · obtain ⟨c1, s1⟩ := (M_congr ha hb).1 e1
    obtain ⟨c2, s2⟩ := (M_congr ha hb).1 e2
    rw [c1, s1, c2, s2] at hs'; linarith
  · obtain ⟨c1, s1⟩ := (M_congr ha hb).1 e1
    obtain ⟨c2, s2⟩ := (M_congr ha hb).1 e2
    rw [c1, s1, c2, s2] at hs'; linarith

/-- `geo.conics.graves.proof`. For every point `P` of the outer ellipse there are exactly two
tangents to the inner ellipse, with different points of contact `M(ψ₁)` and `M(ψ₂)`. The arc
`ψ₁ ≤ ψ ≤ ψ₂` lies in the triangle, no point of the other arc `ψ₂ < ψ < ψ₁ + 2π` does, and the
two distances and the length of this other arc have the same sum `C` for all `P`. -/
theorem graves (a b l : ℝ) (hb : 0 < b) (hab : b < a) (hl : 0 < l) :
    BijOn (M a b) (Ico 0 (2 * π)) (ellipse a b) ∧
    ∃ C : ℝ, ∀ P ∈ ellipse √(a ^ 2 + l) √(b ^ 2 + l),
      (∃ ψ₁ ψ₂, Contact a b P ψ₁ ψ₂) ∧
      ∀ ψ₁ ψ₂, Contact a b P ψ₁ ψ₂ →
        M a b ψ₁ ≠ M a b ψ₂ ∧
        {X | X ∈ ellipse a b ∧ P ∈ tangent a b X} = {M a b ψ₁, M a b ψ₂} ∧
        (∀ ψ ∈ Icc ψ₁ ψ₂, M a b ψ ∈ convexHull ℝ {P, M a b ψ₁, M a b ψ₂}) ∧
        (∀ ψ ∈ Ioo ψ₂ (ψ₁ + 2 * π), M a b ψ ∉ convexHull ℝ {P, M a b ψ₁, M a b ψ₂}) ∧
        dist P (M a b ψ₁) + dist P (M a b ψ₂) +
          ∫ ψ in ψ₂..ψ₁ + 2 * π, ‖deriv (M a b) ψ‖ = C := by
  have ha := hb.trans hab
  refine ⟨step_one ha hb, ?_⟩
  let L : ℝ → ℝ := fun t =>
    Λ a b (P a b l t) (mid a b l t - half a b l t) (mid a b l t + half a b l t)
  have dL (t : ℝ) : HasDerivAt L 0 t :=
    step_four ha hb hl
      ((differentiable_mid hl t).hasDerivAt.fun_sub (differentiable_half ha hb t).hasDerivAt)
      ((differentiable_mid hl t).hasDerivAt.fun_add (differentiable_half ha hb t).hasDerivAt)
      (contact_P ha hb hl t)
  have const (t : ℝ) : L t = L 0 :=
    is_const_of_deriv_eq_zero (fun t => (dL t).differentiableAt) (fun t => (dL t).deriv) t 0
  refine ⟨L 0, fun X hX => ?_⟩
  obtain ⟨t, rfl⟩ := P_surj hl hX
  refine ⟨⟨_, _, contact_P ha hb hl t⟩, fun ψ₁ ψ₂ h => ?_⟩
  obtain ⟨h1, -, h2⟩ := contact_points ha hb h
  obtain ⟨h3, h4⟩ := arcs ha hb h
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [step_two ha hb h, Λ_unique ha hb (contact_P ha hb hl t) h]
  exact const t

end Arche.Lessons.Conics.Graves
