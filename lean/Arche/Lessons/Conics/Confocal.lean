import Arche.Lessons.Conics.Focal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Ivory's equal diagonals

Certificate for `geo.conics.confocal.proof`. The foci come from `Focal.lean`. The square of
the distance from the centre is a function of `u` plus a function of `v`, and the scalar
product does not change when `v` and `v'` are exchanged.
-/

namespace Arche.Lessons.Conics.Confocal

open Real Arche.Lessons.Conics.Focal
open scoped RealInnerProductSpace

/-- The point `P(u, v)`. -/
noncomputable def P (c u v : ℝ) : Plane := !₂[c * cosh u * cos v, c * sinh u * sin v]

/-- The vector `∂P/∂u`. -/
noncomputable def Pu (c u v : ℝ) : Plane := !₂[c * (sinh u * cos v), c * (cosh u * sin v)]

/-- The vector `∂P/∂v`. -/
noncomputable def Pv (c u v : ℝ) : Plane := !₂[c * -(cosh u * sin v), c * (sinh u * cos v)]

theorem inner_eq (x y x' y' : ℝ) : ⟪(!₂[x, y] : Plane), !₂[x', y']⟫ = x * x' + y * y' := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Step 1, the curves with fixed `u > 0`: the points `P(u, v)` form the ellipse with the
half axes `c cosh u` and `c sinh u`. -/
theorem step_one_ellipse {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    Set.range (P c u) = ellipse (c * cosh u) (c * sinh u) := by
  have h1 : 0 < cosh u := cosh_pos u
  have h2 : 0 < sinh u := sinh_pos_iff.2 hu
  ext X
  constructor
  · rintro ⟨v, rfl⟩
    change (c * cosh u * cos v) ^ 2 / (c * cosh u) ^ 2 +
      (c * sinh u * sin v) ^ 2 / (c * sinh u) ^ 2 = 1
    field_simp
    exact cos_sq_add_sin_sq v
  · intro hX
    have hX : X 0 ^ 2 / (c * cosh u) ^ 2 + X 1 ^ 2 / (c * sinh u) ^ 2 = 1 := hX
    -- a pair of numbers with the sum of squares `1` is `(cos v, sin v)`
    have hz : ‖(⟨X 0 / (c * cosh u), X 1 / (c * sinh u)⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk, one_pow,
        ← hX]
      ring
    have h0 : (⟨X 0 / (c * cosh u), X 1 / (c * sinh u)⟩ : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, hz]; exact one_ne_zero
    refine ⟨Complex.arg ⟨X 0 / (c * cosh u), X 1 / (c * sinh u)⟩, ?_⟩
    ext i
    fin_cases i
    · change c * cosh u * cos _ = X 0
      rw [Complex.cos_arg h0, hz]; field_simp
    · change c * sinh u * sin _ = X 1
      rw [Complex.sin_arg, hz]; field_simp

/-- Step 1, the curves with fixed `v`: they lie on the hyperbola. -/
theorem step_one_hyperbola {c v : ℝ} (hc : 0 < c) (h1 : cos v ≠ 0) (h2 : sin v ≠ 0) (u : ℝ) :
    P c u v ∈ hyperbola (c * |cos v|) (c * |sin v|) := by
  change (c * cosh u * cos v) ^ 2 / (c * |cos v|) ^ 2 -
    (c * sinh u * sin v) ^ 2 / (c * |sin v|) ^ 2 = 1
  rw [mul_pow c |cos v|, mul_pow c |sin v|, sq_abs, sq_abs]
  field_simp
  exact cosh_sq_sub_sinh_sq u

/-- `v` is not a multiple of `π/2` exactly when `cos v` and `sin v` are not `0`. -/
theorem not_multiple {v : ℝ} (hv : ∀ k : ℤ, v ≠ k * (π / 2)) : cos v ≠ 0 ∧ sin v ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 h
    exact hv (2 * k + 1) (by rw [hk]; push_cast; ring)
  · intro h
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h
    exact hv (2 * k) (by rw [← hk]; push_cast; ring)

/-- Step 1, the foci of the ellipse are `(±c, 0)`. -/
theorem step_one_foci_ellipse {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ellipse (c * cosh u) (c * sinh u) =
      {X | dist X !₂[c, 0] + dist X !₂[-c, 0] = 2 * (c * cosh u)} := by
  have h := focal.1 (c * cosh u) (c * sinh u) (mul_pos hc (sinh_pos_iff.2 hu))
    (mul_le_mul_of_nonneg_left (sinh_lt_cosh u).le hc.le)
  rwa [show (c * cosh u) ^ 2 - (c * sinh u) ^ 2 = c ^ 2 by
    linear_combination c ^ 2 * cosh_sq_sub_sinh_sq u, sqrt_sq hc.le] at h

/-- Step 1, the foci of the hyperbola are `(±c, 0)`. -/
theorem step_one_foci_hyperbola {c v : ℝ} (hc : 0 < c) (h1 : cos v ≠ 0) (h2 : sin v ≠ 0) :
    hyperbola (c * |cos v|) (c * |sin v|) =
      {X | |dist X !₂[c, 0] - dist X !₂[-c, 0]| = 2 * (c * |cos v|)} := by
  have h := focal.2.1 (c * |cos v|) (c * |sin v|) (by positivity) (by positivity)
  rwa [show (c * |cos v|) ^ 2 + (c * |sin v|) ^ 2 = c ^ 2 by
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    linear_combination c ^ 2 * cos_sq_add_sin_sq v, sqrt_sq hc.le] at h

/-- A curve in the plane is differentiated in each coordinate. -/
theorem hasDerivAt_plane {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => (!₂[f t, g t] : Plane)) !₂[f', g'] t := by
  have h : HasDerivAt (fun t => ![f t, g t]) ![f', g'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    t h

/-- Step 2. The two partial derivatives, and their scalar product is `0`. -/
theorem step_two (c u v : ℝ) :
    HasDerivAt (fun u => P c u v) (Pu c u v) u ∧ HasDerivAt (fun v => P c u v) (Pv c u v) v ∧
      ⟪Pu c u v, Pv c u v⟫ = 0 := by
  refine ⟨hasDerivAt_plane ?_ ?_, hasDerivAt_plane ?_ ?_, ?_⟩
  · convert ((hasDerivAt_cosh u).const_mul c).mul_const (cos v) using 1; ring
  · convert ((hasDerivAt_sinh u).const_mul c).mul_const (sin v) using 1; ring
  · convert (hasDerivAt_cos v).const_mul (c * cosh u) using 1; ring
  · convert (hasDerivAt_sin v).const_mul (c * sinh u) using 1; ring
  · rw [Pu, Pv, inner_eq]; ring

/-- For `u ≠ 0` both vectors are different from `0`, so they are directions of tangents. -/
theorem derivatives_ne_zero {c u : ℝ} (hc : 0 < c) (hu : u ≠ 0) (v : ℝ) :
    Pu c u v ≠ 0 ∧ Pv c u v ≠ 0 := by
  have hs : 0 < sinh u ^ 2 := by have := sinh_ne_zero.2 hu; positivity
  have key : 0 < c ^ 2 * (sinh u ^ 2 + sin v ^ 2) := by positivity
  constructor
  · intro h
    have e : ⟪Pu c u v, Pu c u v⟫ = c ^ 2 * (sinh u ^ 2 + sin v ^ 2) := by
      rw [Pu, inner_eq]
      linear_combination c ^ 2 * sinh u ^ 2 * cos_sq_add_sin_sq v +
        c ^ 2 * sin v ^ 2 * cosh_sq_sub_sinh_sq u
    rw [h, inner_zero_left] at e
    linarith
  · intro h
    have e : ⟪Pv c u v, Pv c u v⟫ = c ^ 2 * (sinh u ^ 2 + sin v ^ 2) := by
      rw [Pv, inner_eq]
      linear_combination c ^ 2 * sinh u ^ 2 * cos_sq_add_sin_sq v +
        c ^ 2 * sin v ^ 2 * cosh_sq_sub_sinh_sq u
    rw [h, inner_zero_left] at e
    linarith

/-- Step 3. `|P(u,v)|² = c²(cosh² u + cos² v - 1)`. -/
theorem step_three (c u v : ℝ) : ‖P c u v‖ ^ 2 = c ^ 2 * (cosh u ^ 2 + cos v ^ 2 - 1) := by
  have h : cosh u ^ 2 * cos v ^ 2 + sinh u ^ 2 * sin v ^ 2 = cosh u ^ 2 + cos v ^ 2 - 1 := by
    rw [sinh_sq, sin_sq]; ring
  rw [← real_inner_self_eq_norm_sq, P, inner_eq, ← h]; ring

/-- Step 4. Expand the squares of the two diagonals. -/
theorem step_four (c u u' v v' : ℝ) : ‖P c u v - P c u' v'‖ = ‖P c u v' - P c u' v‖ := by
  have hin : ⟪P c u v, P c u' v'⟫ = ⟪P c u v', P c u' v⟫ := by
    simp only [P, inner_eq]; ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real, hin,
    step_three, step_three, step_three, step_three]
  ring

/-- `geo.conics.confocal.proof`: the curves and their foci, the right angles (a) and the
equal diagonals (b). -/
theorem confocal (c : ℝ) (hc : 0 < c) :
    (∀ u, 0 < u → Set.range (P c u) = ellipse (c * cosh u) (c * sinh u) ∧
      ellipse (c * cosh u) (c * sinh u) =
        {X | dist X !₂[c, 0] + dist X !₂[-c, 0] = 2 * (c * cosh u)}) ∧
    (∀ v, (∀ k : ℤ, v ≠ k * (π / 2)) →
      Set.range (fun u => P c u v) ⊆
        {X | X 0 ^ 2 / (c ^ 2 * cos v ^ 2) - X 1 ^ 2 / (c ^ 2 * sin v ^ 2) = 1} ∧
      {X : Plane | X 0 ^ 2 / (c ^ 2 * cos v ^ 2) - X 1 ^ 2 / (c ^ 2 * sin v ^ 2) = 1} =
        {X | |dist X !₂[c, 0] - dist X !₂[-c, 0]| = 2 * (c * |cos v|)}) ∧
    (∀ u v, ⟪deriv (fun u => P c u v) u, deriv (fun v => P c u v) v⟫ = 0 ∧
      (u ≠ 0 → deriv (fun u => P c u v) u ≠ 0 ∧ deriv (fun v => P c u v) v ≠ 0)) ∧
    ∀ u u' v v', dist (P c u v) (P c u' v') = dist (P c u v') (P c u' v) := by
  refine ⟨fun u hu => ⟨step_one_ellipse hc hu, step_one_foci_ellipse hc hu⟩, fun v hv => ?_,
    fun u v => ?_, fun u u' v v' => ?_⟩
  · obtain ⟨h1, h2⟩ := not_multiple hv
    have e : {X : Plane | X 0 ^ 2 / (c ^ 2 * cos v ^ 2) - X 1 ^ 2 / (c ^ 2 * sin v ^ 2) = 1} =
        hyperbola (c * |cos v|) (c * |sin v|) := by
      rw [hyperbola, mul_pow, mul_pow, sq_abs, sq_abs]
    rw [e]
    refine ⟨?_, step_one_foci_hyperbola hc h1 h2⟩
    rintro _ ⟨u, rfl⟩
    exact step_one_hyperbola hc h1 h2 u
  · obtain ⟨d1, d2, h⟩ := step_two c u v
    rw [d1.deriv, d2.deriv]
    exact ⟨h, fun hu => derivatives_ne_zero hc hu v⟩
  · rw [dist_eq_norm, dist_eq_norm]; exact step_four c u u' v v'

end Arche.Lessons.Conics.Confocal
