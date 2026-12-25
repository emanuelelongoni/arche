import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.ThreeHeights.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.dual.basis.three-heights`: on the real line the matching
of a basis vector with its dual vector depends on the basis vector.
-/

open Module

/-- The dual vector `b^*` of the basis vector `b` of the real line: the functional `y ↦ y / b`.
For `b ≠ 0` it is the only functional with the value 1 at `b`, see `star_unique`. -/
noncomputable def star (b : ℝ) : Dual ℝ ℝ := b⁻¹ • LinearMap.id

theorem star_apply (b y : ℝ) : star b y = y / b := by
  simp [star, div_eq_inv_mul]

/-- `b^*` is the only functional with the value 1 at `b`. -/
theorem star_unique {b : ℝ} (hb : b ≠ 0) (f : Dual ℝ ℝ) : f b = 1 ↔ f = star b := by
  constructor
  · intro h
    refine LinearMap.ext fun y => ?_
    have hy : y = (y / b) • b := by simp [hb]
    rw [star_apply]
    conv_lhs => rw [hy, map_smul, h, smul_eq_mul, mul_one]
  · rintro rfl
    rw [star_apply, div_self hb]

/-- The linear map from the real line to its dual that sends `b` to `b^*` (for `b ≠ 0`; see
`J_unique`). -/
noncomputable def J (b : ℝ) : ℝ →ₗ[ℝ] Dual ℝ ℝ := (star b).smulRight (star b)

theorem J_apply (b x y : ℝ) : J b x y = x / b * (y / b) := by
  simp [J, star_apply]

/-- `J b` is the only linear map that sends `b` to `b^*`. -/
theorem J_unique {b : ℝ} (hb : b ≠ 0) (F : ℝ →ₗ[ℝ] Dual ℝ ℝ) : F b = star b ↔ F = J b := by
  have hJ : J b b = star b := LinearMap.ext fun y => by
    rw [J_apply, star_apply, div_self hb, one_mul]
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    have hx : x = (x / b) • b := by simp [hb]
    rw [hx, map_smul, map_smul, h, hJ]
  · rintro rfl
    exact hJ

/-- `J b` is an isomorphism. -/
theorem J_bijective {b : ℝ} (hb : b ≠ 0) : Function.Bijective (J b) := by
  constructor
  · intro x x' h
    have h1 := LinearMap.congr_fun h b
    rw [J_apply, J_apply, div_self hb, mul_one, mul_one] at h1
    field_simp at h1
    exact h1
  · intro f
    refine ⟨f b * b, LinearMap.ext fun y => ?_⟩
    have hy : y = (y / b) • b := by simp [hb]
    rw [J_apply]
    conv_rhs => rw [hy, map_smul, smul_eq_mul]
    field_simp

/-- The claim `m4`. -/
theorem certificate :
    -- for `b ≠ 0` there is exactly one functional with the value 1 at `b`: `b^*`, with `y / b`
    (∀ b : ℝ, b ≠ 0 → (∀ f : Dual ℝ ℝ, f b = 1 ↔ f = star b) ∧ ∀ y, star b y = y / b) ∧
    -- exactly one linear map sends `b` to `b^*`: it is `J b`, and it is an isomorphism
    (∀ b : ℝ, b ≠ 0 → (∀ F : ℝ →ₗ[ℝ] Dual ℝ ℝ, F b = star b ↔ F = J b) ∧
      Function.Bijective (J b)) ∧
    -- `J 1` sends 1 to `y`, and `J 2` sends 1 to `y / 4`; so the two are different
    (∀ y : ℝ, J 1 1 y = y) ∧ (∀ y : ℝ, J 2 1 y = y / 4) ∧ J 1 ≠ J 2 ∧
    -- a basis vector a thousand times as long has a thousandth of the dual vector
    (∀ b c : ℝ, b ≠ 0 → c = 1000 * b → star c = (1 / 1000 : ℝ) • star b) := by
  have h1 : ∀ y : ℝ, J 1 1 y = y := fun y => by simp [J_apply]
  have h2 : ∀ y : ℝ, J 2 1 y = y / 4 := fun y => by
    rw [J_apply]
    ring
  refine ⟨fun b hb => ⟨star_unique hb, star_apply b⟩, fun b hb => ⟨J_unique hb, J_bijective hb⟩,
    h1, h2, fun h => ?_, fun b c hb hc => LinearMap.ext fun y => ?_⟩
  · have h3 := h1 1
    rw [h, h2] at h3
    norm_num at h3
  · rw [LinearMap.smul_apply, star_apply, star_apply, hc, smul_eq_mul]
    field_simp

end Arche.Developments.ThreeHeights.Claim4
