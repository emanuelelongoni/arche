import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

set_option autoImplicit false

namespace Arche.Drills.Items.ShoppingList

/-!
Certificates for two drills of `library/drills/dev.lin.plane.scalar.shopping-list.yaml`.

The plane is `EuclideanSpace ℝ (Fin 2)`, and `⟪p, q⟫` is the scalar product.
-/

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The point `x` is the shadow of `q` on the line of `p`, seen as an arrow from the origin: `x`
lies on the line, and the rest `q - x` is perpendicular to `p`. -/
def IsShadow (q p x : V) : Prop := (∃ t : ℝ, x = t • p) ∧ ⟪p, q - x⟫ = 0

/-- If `p` is not `0`, then `q` has exactly one shadow on the line of `p`, and the length of this
shadow is `|p · q|` divided by the length of `p`. -/
theorem shadow (q : V) {p : V} (hp : p ≠ 0) :
    (∃! x, IsShadow q p x) ∧ ∀ x, IsShadow q p x → ‖x‖ = |⟪p, q⟫| / ‖p‖ := by
  have h0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have key : ∀ x, IsShadow q p x ↔ x = (⟪p, q⟫ / ‖p‖ ^ 2) • p := by
    intro x
    constructor
    · rintro ⟨⟨t, rfl⟩, h⟩
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_eq_zero] at h
      rw [h, mul_div_cancel_right₀ _ (pow_ne_zero 2 h0)]
    · rintro rfl
      refine ⟨⟨_, rfl⟩, ?_⟩
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 h0), sub_self]
  refine ⟨⟨_, (key _).2 rfl, fun x hx => (key x).1 hx⟩, fun x hx => ?_⟩
  rw [(key x).1 hx, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖p‖)]
  field_simp

/-- An arrow of the plane has the length `r ≥ 0` if the squares of its coordinates have the sum
`r²`. -/
theorem norm_eq {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h : v 0 ^ 2 + v 1 ^ 2 = r ^ 2) : ‖v‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    h, Real.sqrt_sq hr]

/-- `length-of-a-shadow`: for `p = (3, 4)` and `q = (5, 0)` in the plane, `p · q = 15`, the shadow
of `q` on the line of `p` has the length `3`, and so has the shadow of `p` on the line of `q`. Each
shadow exists and is unique. The explanation: both arrows have the length `5`, `15 / 5 = 3`, and the
shadow of `p` on the line of `q` is `(3, 0)`, where `3` is the first coordinate of `p`. -/
theorem length_of_a_shadow (p q : EuclideanSpace ℝ (Fin 2)) (hp : p = !₂[3, 4])
    (hq : q = !₂[5, 0]) :
    ⟪p, q⟫ = 15 ∧
    ((∃! x, IsShadow q p x) ∧ ∀ x, IsShadow q p x → ‖x‖ = 3) ∧
    ((∃! x, IsShadow p q x) ∧ ∀ x, IsShadow p q x → ‖x‖ = 3) ∧
    (‖p‖ = 5 ∧ ‖q‖ = 5 ∧ (15 / 5 : ℝ) = 3) ∧ IsShadow p q !₂[3, 0] ∧ p 0 = 3 := by
  have i : ⟪p, q⟫ = 15 := by
    rw [hp, hq]; norm_num [PiLp.inner_apply, Fin.sum_univ_two]
  have np : ‖p‖ = 5 := by
    rw [hp]; exact norm_eq (by norm_num) (by norm_num)
  have nq : ‖q‖ = 5 := by
    rw [hq]; exact norm_eq (by norm_num) (by norm_num)
  have p0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [np]; norm_num)
  have q0 : q ≠ 0 := norm_ne_zero_iff.1 (by rw [nq]; norm_num)
  refine ⟨i, ⟨(shadow q p0).1, fun x hx => ?_⟩, ⟨(shadow p q0).1, fun x hx => ?_⟩,
    ⟨np, nq, by norm_num⟩, ⟨⟨3 / 5, ?_⟩, ?_⟩, by rw [hp]; rfl⟩
  · rw [(shadow q p0).2 x hx, i, np]; norm_num
  · rw [(shadow p q0).2 x hx, real_inner_comm, i, nq]; norm_num
  · rw [hq]; ext i; fin_cases i <;> norm_num
  · rw [hp, hq]; norm_num [PiLp.inner_apply, Fin.sum_univ_two]

/-- `from-three-lengths`: let `p` and `q` be vectors of any real inner product space, so also of the
plane, with the lengths `5` and `8`, and let `p - q`, the third side, have the length `7`. Then `p ·
q = 20`, the cosine of the angle between them is `1/2`, and the angle is `60°`, that is `π / 3`. The
explanation: `49 = 25 + 64 - 2 p · q`, and the cosine is `20/40`. Such a triangle exists in the
plane. -/
theorem from_three_lengths :
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p q : V),
      ‖p‖ = 5 → ‖q‖ = 8 → ‖p - q‖ = 7 →
      ⟪p, q⟫ = 20 ∧ Real.cos (InnerProductGeometry.angle p q) = 1 / 2 ∧
      (49 : ℝ) = 25 + 64 - 2 * ⟪p, q⟫ ∧
      Real.cos (InnerProductGeometry.angle p q) = 20 / 40 ∧
      InnerProductGeometry.angle p q = Real.pi / 3) ∧
    ∃ p q : EuclideanSpace ℝ (Fin 2), ‖p‖ = 5 ∧ ‖q‖ = 8 ∧ ‖p - q‖ = 7 := by
  refine ⟨fun V _ _ p q hp hq hr => ?_, !₂[5, 0], !₂[4, 4 * √3], ?_, ?_, ?_⟩
  · have h := norm_sub_sq_real p q
    rw [hp, hq, hr] at h
    have i : ⟪p, q⟫ = 20 := by linarith
    have c : Real.cos (InnerProductGeometry.angle p q) = 20 / 40 := by
      rw [InnerProductGeometry.cos_angle, i, hp, hq]; norm_num
    have c' : Real.cos (InnerProductGeometry.angle p q) = 1 / 2 := by rw [c]; norm_num
    refine ⟨i, c', by rw [i]; norm_num, c, ?_⟩
    refine Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    rw [c', Real.cos_pi_div_three]
  all_goals
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact norm_eq (by norm_num) (by norm_num [mul_pow, h3])

end Arche.Drills.Items.ShoppingList
