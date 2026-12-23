import Arche.Lessons.Constructions.Fold
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.Convex.Between

/-! An angle is divided into three equal parts by a ruler with two marks (Archimedes). -/

noncomputable section
namespace Arche.Lessons.Constructions.MarkedRuler

open Fold EuclideanGeometry Real
open scoped InnerProductSpace

/-- The figure of the statement for the circle of radius 1 with the centre `O`. -/
structure Neusis (O A B C D : Plane) : Prop where
  other_side : Sbtw ℝ A O D
  on_circle : dist O C = 1
  between : Sbtw ℝ D C B
  marks : dist C D = 1

/-- Two perpendicular unit vectors: the coordinates of the proof. -/
structure Frame (e f : Plane) : Prop where
  e_unit : ‖e‖ = 1
  f_unit : ‖f‖ = 1
  perp : ⟪e, f⟫_ℝ = 0

variable {e f O A B C D : Plane}

lemma Frame.norm_sq (F : Frame e f) (x y : ℝ) : ‖x • e + y • f‖^2 = x^2 + y^2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, F.perp, norm_smul, norm_smul,
    F.e_unit, F.f_unit]
  simp

lemma Frame.norm_one (F : Frame e f) (x y : ℝ) : ‖x • e + y • f‖ = 1 ↔ x^2 + y^2 = 1 := by
  rw [← F.norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

lemma Frame.inner_e (F : Frame e f) (x y : ℝ) : ⟪e, x • e + y • f⟫_ℝ = x := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, F.perp, real_inner_self_eq_norm_sq,
    F.e_unit]
  ring

lemma Frame.inner_f (F : Frame e f) (x y : ℝ) : ⟪f, x • e + y • f⟫_ℝ = y := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm, F.perp,
    real_inner_self_eq_norm_sq, F.f_unit]
  ring

/-- For every position of `O`, `A`, `B` there are coordinates with `A = (1,0)` and
`B = (cos θ, sin θ)`, `sin θ > 0`. -/
lemma frame_exists (hA : dist O A = 1) (hB : dist O B = 1) (h0 : 0 < ∠ A O B)
    (h1 : ∠ A O B < π) : ∃ f, Frame (A - O) f ∧
      B - O = cos (∠ A O B) • (A - O) + sin (∠ A O B) • f := by
  set θ := ∠ A O B with hθ
  have nA : ‖A - O‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hA
  have nB : ‖B - O‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hB
  have i : ⟪A - O, B - O⟫_ℝ = cos θ := by
    have := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - O) (B - O)
    rw [nA, nB, mul_one, mul_one] at this
    exact this.symm
  have s := sin_pos_of_pos_of_lt_pi h0 h1
  have sc := sin_sq_add_cos_sq θ
  let w := B - O - cos θ • (A - O)
  have nw : ‖w‖^2 = sin θ ^ 2 := by
    simp only [w]
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, i, norm_smul, nA, nB, mul_one,
      norm_eq_abs, sq_abs]
    linear_combination -sc
  refine ⟨(sin θ)⁻¹ • w, ⟨nA, ?_, ?_⟩, ?_⟩
  · rw [norm_smul, (sq_eq_sq₀ (norm_nonneg _) s.le).mp nw, norm_of_nonneg (by positivity),
      inv_mul_cancel₀ s.ne']
  · simp only [w]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, i, real_inner_self_eq_norm_sq, nA]
    ring
  · rw [smul_smul, mul_inv_cancel₀ s.ne', one_smul]
    simp only [w]
    abel

/-- Step 1. The pairs `C`, `D` in coordinates, with the conditions on the circle, the line `OA` and
the distance of the marks. The first coordinate of `C` is half of that of `D`. -/
lemma step_one {d x y : ℝ} (hd : 0 < d) (hy : 0 < y) (hC : x^2 + y^2 = 1)
    (hCD : (x + d)^2 + y^2 = 1) :
    ∃ α, 0 < α ∧ α < π / 2 ∧ x = -cos α ∧ y = sin α ∧ d = 2 * cos α := by
  have hx : d = -(2 * x) := by
    have : d * (d + 2 * x) = 0 := by linear_combination hCD - hC
    linarith [(mul_eq_zero.mp this).resolve_left hd.ne']
  have le : -x ≤ 1 := by nlinarith
  have c : cos (arccos (-x)) = -x := cos_arccos (by linarith) le
  have s : sin (arccos (-x)) = y := by
    rw [sin_arccos, sqrt_eq_iff_mul_self_eq (by nlinarith) hy.le]
    linear_combination -hC
  refine ⟨arccos (-x), ?_, arccos_lt_pi_div_two.mpr (by linarith), by linarith, s.symm,
    by linarith⟩
  apply (arccos_nonneg _).lt_of_ne
  intro h
  rw [← h, sin_zero] at s
  linarith

/-- Step 2. If the ray meets the circle again in `B` beyond `C`, then `α = θ/3`. -/
lemma step_two {α θ s : ℝ} (a0 : 0 < α) (a1 : α < π / 2) (t0 : 0 < θ) (t1 : θ < 3 * π / 4)
    (hs : 1 < s) (hx : cos θ = -2 * cos α + s * cos α) (hy : sin θ = s * sin α) :
    α = θ / 3 ∧ s = 4 * cos α ^ 2 - 1 := by
  have pos := pi_pos
  have dist : 4 * cos α ^ 2 - 4 * s * cos α ^ 2 + s^2 = 1 := by
    have h := sin_sq_add_cos_sq θ
    rw [hx, hy] at h
    linear_combination h - s^2 * sin_sq_add_cos_sq α
  have hs' : s = 4 * cos α ^ 2 - 1 := by
    have : (s - 1) * (s + 1 - 4 * cos α ^ 2) = 0 := by linear_combination dist
    linarith [(mul_eq_zero.mp this).resolve_left (by linarith)]
  have small : α < π / 4 := by
    by_contra! h
    have c := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h
    rw [cos_pi_div_four] at c
    have c0 : 0 ≤ cos α := (cos_pos_of_mem_Ioo ⟨by linarith, a1⟩).le
    have : cos α ^ 2 ≤ (√2 / 2)^2 := by gcongr
    rw [div_pow, sq_sqrt (by norm_num)] at this
    linarith
  have triple : cos (3 * α) = cos θ := by
    rw [cos_three_mul, hx, hs']; ring
  have := injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ triple
  exact ⟨by linarith, hs'⟩

/-- Steps 1 and 2 together. The figure is exactly the one with the angle `θ/3`. -/
lemma figure_iff (F : Frame (A - O) f) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 3 * π / 4)
    (hB : B - O = cos θ • (A - O) + sin θ • f) :
    Neusis O A B C D ↔ D = O + (-2 * cos (θ/3)) • (A - O) ∧
      C = O + (-cos (θ/3) • (A - O) + sin (θ/3) • f) := by
  have pos := pi_pos
  have sinpos : 0 < sin θ := sin_pos_of_pos_of_lt_pi t0 (by linarith)
  constructor
  · rintro ⟨side, onC, btw, marks⟩
    obtain ⟨⟨r, ⟨r0, r1⟩, hr⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp side
    obtain ⟨⟨q, ⟨q0, q1⟩, hq⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp btw
    rw [AffineMap.lineMap_apply_module'] at hr hq
    let d := (1 - r) / r
    have d0 : 0 < d := div_pos (by linarith) r0
    have hD : D = O + (-d) • (A - O) := by
      have e1 : r • (D - O) = (-(1 - r)) • (A - O) := by
        have : r • (D - A) = O - A := by rw [← hr]; abel
        rw [show D - O = (D - A) + (A - O) by abel, smul_add, this]; module
      have e2 : D - O = (-d) • (A - O) := by
        rw [show (-d) = r⁻¹ * (-(1 - r)) by simp only [d]; field_simp, mul_smul, ← e1, smul_smul,
          inv_mul_cancel₀ r0.ne', one_smul]
      rw [← e2]; abel
    let x := -d + q * (cos θ + d)
    let y := q * sin θ
    have hC : C - O = x • (A - O) + y • f := by
      have : C - O = q • ((B - O) - (D - O)) + (D - O) := by rw [← hq]; module
      rw [this, hB, hD]
      simp only [x, y]
      module
    have cC : x^2 + y^2 = 1 := by
      rw [← F.norm_one, ← hC, ← dist_eq_norm, dist_comm]; exact onC
    have cD : (x + d)^2 + y^2 = 1 := by
      rw [← F.norm_one, show (x + d) • (A - O) + y • f = C - D by
        rw [show C - D = (C - O) - (D - O) by abel, hC, hD]; module, ← dist_eq_norm]
      exact marks
    obtain ⟨α, a0, a1, xα, yα, dα⟩ := step_one d0 (mul_pos q0 sinpos) cC cD
    have ray : cos θ = -2 * cos α + q⁻¹ * cos α ∧ sin θ = q⁻¹ * sin α := by
      have e1 : cos α = q * (cos θ + d) := by linarith [xα, dα]
      constructor
      · rw [show q⁻¹ * cos α = cos θ + d by rw [e1]; field_simp, dα]; ring
      · rw [← yα]; field_simp
    obtain ⟨rfl, -⟩ := step_two a0 a1 t0 t1 ((one_lt_inv₀ q0).mpr q1) ray.1 ray.2
    refine ⟨by rw [hD, dα]; congr 2; ring, ?_⟩
    rw [← xα, ← yα, ← hC]; abel
  · rintro ⟨hD, hC⟩
    set α := θ / 3 with hα
    have cpos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hs : 1 < 4 * cos α ^ 2 - 1 := by
      have c := cos_lt_cos_of_nonneg_of_le_pi (x := α) (y := π / 4) (by linarith) (by linarith)
        (by linarith)
      rw [cos_pi_div_four] at c
      have : (√2 / 2)^2 < cos α ^ 2 := by gcongr
      rw [div_pow, sq_sqrt (by norm_num)] at this
      linarith
    have ne : A - O ≠ 0 := by rw [← norm_ne_zero_iff, F.e_unit]; norm_num
    have hc : cos θ = 4 * cos α ^ 3 - 3 * cos α := by
      rw [← cos_three_mul]; congr 1; linarith
    have hsin : sin θ = (4 * cos α ^ 2 - 1) * sin α := by
      rw [show θ = 3 * α by linarith, sin_three_mul]
      linear_combination (-4 * sin α) * sin_sq_add_cos_sq α
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨(1 + 2 * cos α)⁻¹,
        ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩, ?_⟩
      · rw [AffineMap.lineMap_apply_module', hD,
          show O + (-2 * cos α) • (A - O) - A = (-(1 + 2 * cos α)) • (A - O) by module, smul_smul,
          mul_neg, inv_mul_cancel₀ (by positivity)]
        module
      · intro h
        rw [hD] at h
        have : (1 + 2 * cos α) • (A - O) = 0 := by
          rw [show (1 + 2 * cos α) • (A - O) = A - (O + (-2 * cos α) • (A - O)) by module, ← h,
            sub_self]
        exact (smul_ne_zero (by positivity) ne) this
    · rw [dist_comm, dist_eq_norm, hC, add_sub_cancel_left, F.norm_one]
      linear_combination sin_sq_add_cos_sq α
    · have hBD : B - D = (4 * cos α ^ 2 - 1) • (C - D) := by
        rw [show B - D = (B - O) - (D - O) by abel, hB, hD, hC, hc, hsin]; module
      refine sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨(4 * cos α ^ 2 - 1)⁻¹,
        ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hs⟩, ?_⟩, ?_⟩
      · rw [AffineMap.lineMap_apply_module', hBD, smul_smul, inv_mul_cancel₀ (by linarith)]
        module
      · intro h
        have e : B - D = (cos θ + 2 * cos α) • (A - O) + sin θ • f := by
          rw [show B - D = (B - O) - (D - O) by abel, hB, hD]; module
        have z := F.inner_f (cos θ + 2 * cos α) (sin θ)
        rw [← e, h, sub_self, inner_zero_right] at z
        linarith
    · rw [dist_eq_norm, hC, hD, show O + (-cos α • (A - O) + sin α • f) -
        (O + (-2 * cos α) • (A - O)) = cos α • (A - O) + sin α • f by module, F.norm_one]
      exact cos_sq_add_sin_sq α

/-- Step 3. The angle at `D`. -/
lemma angle_at (F : Frame (A - O) f) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 3 * π / 4)
    (hB : B - O = cos θ • (A - O) + sin θ • f) (h : Neusis O A B C D) : ∠ O D B = θ / 3 := by
  have pos := pi_pos
  obtain ⟨hD, hC⟩ := (figure_iff F t0 t1 hB).mp h
  have cpos : 0 < cos (θ/3) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨⟨q, ⟨q0, q1⟩, hq⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h.between
  rw [AffineMap.lineMap_apply_module'] at hq
  have dO : O - D = (2 * cos (θ/3)) • (A - O) := by rw [hD]; module
  have dC : q • (B - D) = cos (θ/3) • (A - O) + sin (θ/3) • f := by
    rw [show q • (B - D) = C - D by rw [← hq]; abel, hC, hD]; module
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, dO,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (by positivity),
    ← InnerProductGeometry.angle_smul_right_of_pos _ _ q0, dC, InnerProductGeometry.angle,
    F.inner_e, F.e_unit, (F.norm_one _ _).mpr (cos_sq_add_sin_sq _), mul_one, div_one]
  exact arccos_cos (by linarith) (by linarith)

/-- geo.constructions.marked-ruler.proof. There is exactly one figure, and its angle at `D` is a
third of the given angle. -/
theorem trisection (O A B : Plane) (hA : dist O A = 1) (hB : dist O B = 1)
    (h0 : 0 < ∠ A O B) (h1 : ∠ A O B < 3 * π / 4) :
    (∃! p : Plane × Plane, Neusis O A B p.1 p.2) ∧
    ∀ C D : Plane, Neusis O A B C D → ∠ O D B = ∠ A O B / 3 := by
  obtain ⟨f, F, eB⟩ := frame_exists hA hB h0 (by linarith [pi_pos])
  refine ⟨⟨(_, _), (figure_iff F h0 h1 eB).mpr ⟨rfl, rfl⟩, ?_⟩,
    fun C D h => angle_at F h0 h1 eB h⟩
  rintro ⟨C, D⟩ h
  obtain ⟨hD, hC⟩ := (figure_iff F h0 h1 eB).mp h
  exact Prod.ext hC hD

end Arche.Lessons.Constructions.MarkedRuler
