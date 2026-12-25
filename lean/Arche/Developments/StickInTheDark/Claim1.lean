import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.operators.dual-norm.stick-in-the-dark`, stated in the
opening about the stick and its shadows.
-/

open scoped InnerProductSpace

/-- Space with the usual length. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The shadow of `x`, as a vector, on a wall with the unit normal `n`, for light that falls straight
on the wall. -/
noncomputable def shadow (n x : Space) : Space := x - ⟪x, n⟫_ℝ • n

/-- The shadow is parallel to the wall, and what is taken away is orthogonal to the wall. -/
theorem shadow_wall {n : Space} (hn : ‖n‖ = 1) (x : Space) : ⟪shadow n x, n⟫_ℝ = 0 := by
  rw [shadow, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

theorem shadow_sq {n : Space} (hn : ‖n‖ = 1) (x : Space) :
    ‖shadow n x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, n⟫_ℝ ^ 2 := by
  rw [shadow, norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, Real.norm_eq_abs, mul_one,
    sq_abs]
  ring

/-- The claim `m1`, and the same for the shadow on a whole wall. -/
theorem certificate (x : Space) :
    -- the shadow `|⟨x, u⟩|` in the direction `u` is never longer than `x`
    (∀ u : Space, ‖u‖ = 1 → |⟪x, u⟫_ℝ| ≤ ‖x‖) ∧
    -- and shows the full length for the direction of `x`
    (x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 ∧ |⟪x, ‖x‖⁻¹ • x⟫_ℝ| = ‖x‖) ∧
    -- on a wall with the unit normal `n` the shadow is never longer than the stick, and it shows the
    -- full length just when the stick is parallel to the wall
    (∀ n : Space, ‖n‖ = 1 → ⟪shadow n x, n⟫_ℝ = 0 ∧ ‖shadow n x‖ ≤ ‖x‖ ∧
      (‖shadow n x‖ = ‖x‖ ↔ ⟪x, n⟫_ℝ = 0) ∧
      -- its length is `|⟨x, u⟩|` for a direction `u` of the wall that is parallel to it
      ∀ u : Space, ‖u‖ = 1 → (∃ t : ℝ, shadow n x = t • u) → ⟪u, n⟫_ℝ = 0 →
        ‖shadow n x‖ = |⟪x, u⟫_ℝ|) := by
  refine ⟨fun u hu => ?_, fun hx => ?_, fun n hn => ⟨shadow_wall hn x, ?_, ?_, ?_⟩⟩
  · simpa [hu] using abs_real_inner_le_norm x u
  · have pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    constructor
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ pos.ne']
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ pos.ne',
        abs_norm]
  · refine le_of_sq_le_sq ?_ (norm_nonneg x)
    rw [shadow_sq hn]
    linarith [sq_nonneg ⟪x, n⟫_ℝ]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), shadow_sq hn, sub_eq_self]
    exact pow_eq_zero_iff two_ne_zero
  · rintro u hu ⟨t, ht⟩ hun
    have e : ⟪x, u⟫_ℝ = t := by
      have h : ⟪shadow n x, u⟫_ℝ = ⟪x, u⟫_ℝ := by
        rw [shadow, inner_sub_left, real_inner_smul_left, real_inner_comm, real_inner_comm u n, hun,
          mul_zero, sub_zero, real_inner_comm]
      rw [← h, ht, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      ring
    rw [e, ht, norm_smul, hu, mul_one, Real.norm_eq_abs]

end Arche.Developments.StickInTheDark.Claim1
