import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoTurns.Claim2

open Matrix
open scoped RealInnerProductSpace

/-!
Certificate for the claim `m2` of `dev.lin.spectral.orthogonal.two-turns`: how an operator that
keeps inner products splits off a line or a plane.
-/

/-- The matrix of the turn of the plane by the angle `t`. -/
noncomputable def turn (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

/-- The turn by `-t` undoes the turn by `t`. -/
theorem turn_mul_turn_neg (t : ℝ) : turn t * turn (-t) = 1 := by
  have h := Real.sin_sq_add_cos_sq t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith

/-- The claim `m2`. -/
theorem certificate :
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (T : V →ₗ[ℝ] V), (∀ v w : V, ⟪T v, T w⟫ = ⟪v, w⟫) →
      -- `T` has an inverse `S`
      ∃ S : V →ₗ[ℝ] V, (∀ v, S (T v) = v) ∧ (∀ v, T (S v) = v) ∧
        -- if `T v + T⁻¹ v = c v`, then `T` maps the span of `v` and `T v` into itself
        (∀ (v : V) (c : ℝ), T v + S v = c • v →
          ∀ x ∈ Submodule.span ℝ {v, T v}, T x ∈ Submodule.span ℝ {v, T v}) ∧
        -- if `T` maps `U` into itself, then also the space perpendicular to `U`
        (∀ U : Submodule ℝ V, (∀ x ∈ U, T x ∈ U) → ∀ x ∈ Uᗮ, T x ∈ Uᗮ)) ∧
    -- the turn of the plane by `t`: it has an inverse, and the sum is `2 cos t` times the identity
    (∀ t : ℝ, turn t * (turn t)⁻¹ = 1 ∧
      turn t + (turn t)⁻¹ = (2 * Real.cos t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro V _ _ _ T hT
    have inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have := hT v v
      rw [hv, inner_zero_left] at this
      exact inner_self_eq_zero.1 this.symm
    let e := LinearEquiv.ofInjectiveEndo T inj
    have he : ∀ v, e v = T v := fun v => rfl
    refine ⟨e.symm.toLinearMap, fun v => e.symm_apply_apply v, fun v => e.apply_symm_apply v,
      ?_, ?_⟩
    · intro v c h x hx
      have h2 : T (T v) = c • T v - v := by
        have := congrArg T h
        rw [map_add, map_smul] at this
        have h3 : T (e.symm.toLinearMap v) = v := e.apply_symm_apply v
        rw [h3] at this
        exact eq_sub_of_add_eq this
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
      refine Submodule.mem_span_pair.2 ⟨-b, a + b * c, ?_⟩
      rw [map_add, map_smul, map_smul, h2]
      module
    · intro U hU x hx
      -- `T` is injective on `U`, so it maps `U` onto `U`
      have surj : Function.Surjective (T.restrict hU) :=
        LinearMap.surjective_of_injective fun a b h =>
          Subtype.ext (inj (congrArg Subtype.val h))
      intro u hu
      obtain ⟨u', hu'⟩ := surj ⟨u, hu⟩
      have : T u' = u := congrArg Subtype.val hu'
      rw [← this, hT]
      exact hx u' u'.2
  · intro t
    have h : (turn t)⁻¹ = turn (-t) := inv_eq_right_inv (turn_mul_turn_neg t)
    refine ⟨by rw [h, turn_mul_turn_neg], ?_⟩
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn] <;> ring

end Arche.Developments.TwoTurns.Claim2
