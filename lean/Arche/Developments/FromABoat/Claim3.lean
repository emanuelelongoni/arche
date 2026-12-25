import Arche.Lessons.Physics.Collisions
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod

set_option autoImplicit false

namespace Arche.Developments.FromABoat.Claim3

open Arche.Lessons.Physics.Collisions

/-- Claim m3, with `common m₁ m₂ v₁ v₂ = (m₁ v₁ + m₂ v₂) / (m₁ + m₂)`, written `c`. The first part: `c` is the
only velocity from which the total momentum is `0`. The second: opposite momenta `p, -p` that become
`p', -p'` with the same energy are kept or reversed. The third: the map
`(v₁, v₂) ↦ (2c - v₁, 2c - v₂)` is linear, keeps the momentum, and applied twice is the identity. -/
theorem certificate (m₁ m₂ : ℝ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    (∀ v₁ v₂ u : ℝ, m₁ * (v₁ - u) + m₂ * (v₂ - u) = 0 ↔ u = common m₁ m₂ v₁ v₂) ∧
    (∀ p p' : ℝ, p ^ 2 / (2 * m₁) + (-p) ^ 2 / (2 * m₂) = p' ^ 2 / (2 * m₁) + (-p') ^ 2 / (2 * m₂) →
      p' = p ∨ p' = -p) ∧
    (∃ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ,
      (∀ v₁ v₂ : ℝ, L (v₁, v₂) =
        (2 * common m₁ m₂ v₁ v₂ - v₁, 2 * common m₁ m₂ v₁ v₂ - v₂)) ∧
      (∀ v : ℝ × ℝ, m₁ * (L v).1 + m₂ * (L v).2 = m₁ * v.1 + m₂ * v.2) ∧
      ∀ v : ℝ × ℝ, L (L v) = v) := by
  have hs : m₁ + m₂ ≠ 0 := by positivity
  refine ⟨fun v₁ v₂ u => ?_, fun p p' h => ?_, ?_⟩
  · rw [common, eq_div_iff hs]
    constructor <;> intro h <;> linarith
  · have K : 0 < 1 / (2 * m₁) + 1 / (2 * m₂) := by positivity
    have e : (1 / (2 * m₁) + 1 / (2 * m₂)) * p' ^ 2 = (1 / (2 * m₁) + 1 / (2 * m₂)) * p ^ 2 := by
      linear_combination -h
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ K.ne' e)
  · refine ⟨{ toFun := fun v => reflect m₁ m₂ v.1 v.2, map_add' := ?_, map_smul' := ?_ },
      fun _ _ => rfl, fun v => ?_, fun v => ?_⟩
    · intro v w
      refine Prod.ext ?_ ?_ <;> simp only [reflect, common, Prod.fst_add, Prod.snd_add] <;> ring
    · intro r v
      refine Prod.ext ?_ ?_ <;>
        simp only [reflect, common, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;>
        ring
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, reflect, common]
      field_simp; ring
    · refine Prod.ext ?_ ?_ <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, reflect, common] <;>
        field_simp <;> ring

end Arche.Developments.FromABoat.Claim3
