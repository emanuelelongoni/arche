import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.operators.dual-norm.stick-in-the-dark`, stated in the
section "Honest measurements" about the line on which a measurement shows `1`.
-/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If `|f x| > ‖x‖`, then `x / f x` is a place inside the ball on which `f` shows `1`. -/
theorem honest_iff (f : StrongDual ℝ V) : ‖f‖ ≤ 1 ↔ ¬ ∃ x, ‖x‖ < 1 ∧ f x = 1 := by
  constructor
  · rintro h ⟨x, hx, e⟩
    have := (f.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) h)
    rw [e, norm_one] at this
    linarith
  · intro h
    refine f.opNorm_le_bound zero_le_one fun x => ?_
    by_contra hx
    rw [one_mul, not_le] at hx
    have pos : 0 < ‖f x‖ := (norm_nonneg x).trans_lt hx
    refine h ⟨(f x)⁻¹ • x, ?_, ?_⟩
    · rwa [norm_smul, norm_inv, inv_mul_lt_iff₀ pos, mul_one]
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (norm_pos_iff.1 pos)]

/-- The claim `m3`. -/
theorem certificate (f : StrongDual ℝ V) (hf : f ≠ 0) :
    -- honest means that the places on which `f` shows `1` do not enter the ball
    (‖f‖ ≤ 1 ↔ ¬ ∃ x, ‖x‖ < 1 ∧ f x = 1) ∧
    -- an honest `f` shows the full length of `x` just when the place of length `1` in the direction
    -- of `x` is one of them
    (‖f‖ ≤ 1 → ∀ x, x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 ∧ (f x = ‖x‖ ↔ f (‖x‖⁻¹ • x) = 1)) ∧
    -- in the plane these places form a line
    (Module.finrank ℝ V = 2 → ∃ p v : V, v ≠ 0 ∧ {x | f x = 1} = {x | ∃ t : ℝ, x = p + t • v}) := by
  refine ⟨honest_iff f, fun _ x hx => ?_, fun h2 => ?_⟩
  · have pos : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ pos], ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_eq_one₀ pos, eq_comm]
  · obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (ContinuousLinearMap.ext h)
    have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ h2
    have onto : LinearMap.range (f : V →ₗ[ℝ] ℝ) = ⊤ :=
      LinearMap.range_eq_top.2 fun r => ⟨(r / f z) • z, by simp [hz]⟩
    have rank := LinearMap.finrank_range_add_finrank_ker (f : V →ₗ[ℝ] ℝ)
    rw [onto, finrank_top, Module.finrank_self, h2] at rank
    obtain ⟨v, hv, all⟩ := finrank_eq_one_iff'.1
      (show Module.finrank ℝ (LinearMap.ker (f : V →ₗ[ℝ] ℝ)) = 1 by omega)
    have fv : f v = 0 := v.2
    have fp : f ((f z)⁻¹ • z) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
    refine ⟨(f z)⁻¹ • z, v, fun h => hv (Subtype.ext h), Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
    · have hx : f x = 1 := hx
      obtain ⟨t, ht⟩ := all ⟨x - (f z)⁻¹ • z, by
        rw [LinearMap.mem_ker]
        change f (x - (f z)⁻¹ • z) = 0
        rw [map_sub, hx, fp, sub_self]⟩
      have ht : t • (v : V) = x - (f z)⁻¹ • z := congrArg Subtype.val ht
      exact ⟨t, by rw [ht]; abel⟩
    · rintro ⟨t, rfl⟩
      change f _ = 1
      rw [map_add, fp, map_smul, fv, smul_zero, add_zero]

end Arche.Developments.StickInTheDark.Claim3
