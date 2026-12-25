import Mathlib.Analysis.InnerProductSpace.Positive

set_option autoImplicit false

namespace Arche.Developments.PreferredRoot.Claim2

open scoped ComplexOrder

/-!
Certificate for the claim `m2` of `dev.lin.spectral.root.the-preferred-root`, stated in the section
"Operators that are not negative" and in the margin note on the zero.
-/

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If the form of a positive operator is `0` at `v`, then the operator sends `v` to `0`. The
proof looks at the form at `v + t T v` for a suitable negative `t`. -/
theorem apply_eq_zero {T : E →ₗ[𝕜] E} (hT : T.IsPositive) {v : E} (hv : inner 𝕜 (T v) v = 0) :
    T v = 0 := by
  set w := T v with hw
  have hc : 0 ≤ RCLike.re (inner 𝕜 (T w) w) := hT.re_inner_nonneg_left w
  set c := RCLike.re (inner 𝕜 (T w) w) with hcdef
  have h1 : RCLike.re (inner 𝕜 w w) = ‖w‖ ^ 2 := inner_self_eq_norm_sq w
  have h2 : inner 𝕜 (T w) v = inner 𝕜 w w := by rw [hT.isSymmetric w v]
  have key : ∀ t : ℝ, 0 ≤ 2 * t * ‖w‖ ^ 2 + t ^ 2 * c := by
    intro t
    have h := hT.re_inner_nonneg_left (v + (t : 𝕜) • w)
    rw [map_add, map_smul, ← hw, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hv, h2,
      RCLike.conj_ofReal] at h
    simp only [map_add, map_zero, RCLike.re_ofReal_mul, h1, ← hcdef] at h
    linarith
  have hpos : 0 < c + 1 := by linarith
  have hs : ‖w‖ ^ 2 = 0 := by
    by_contra hne
    have hp : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hk := key (-(‖w‖ ^ 2 / (c + 1)))
    have e : 2 * -(‖w‖ ^ 2 / (c + 1)) * ‖w‖ ^ 2 + (-(‖w‖ ^ 2 / (c + 1))) ^ 2 * c =
        -((‖w‖ ^ 2) ^ 2 * (c + 2) / (c + 1) ^ 2) := by
      field_simp
      ring
    rw [e] at hk
    have : 0 < (‖w‖ ^ 2) ^ 2 * (c + 2) / (c + 1) ^ 2 := by positivity
    linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hs)

/-- The claim `m2`, over the real and over the complex numbers. -/
theorem certificate {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E)
    -- `T` is self-adjoint
    (hs : ∀ v w, inner 𝕜 (T v) w = inner 𝕜 v (T w))
    -- and its form has no negative value
    (hp : ∀ v, 0 ≤ inner 𝕜 (T v) v) (v : E) (hv : inner 𝕜 (T v) v = 0) :
    T v = 0 :=
  apply_eq_zero ((LinearMap.isPositive_iff T).2 ⟨hs, hp⟩) hv

end Arche.Developments.PreferredRoot.Claim2
