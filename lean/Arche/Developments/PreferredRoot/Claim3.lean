import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum

set_option autoImplicit false

namespace Arche.Developments.PreferredRoot.Claim3

open scoped ComplexOrder

/-!
Certificate for the claim `m3` of `dev.lin.spectral.root.the-preferred-root`, stated in the section
"Products and order". A positive operator is Mathlib's `LinearMap.IsPositive`: it is self-adjoint
and its form has no negative value.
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

/-- A self-adjoint operator without negative eigenvalues is positive. -/
theorem isPositive_of_eigenvalues [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (h : ∀ (a : ℝ) (v : E), v ≠ 0 → T v = (a : 𝕜) • v → 0 ≤ a) : T.IsPositive := by
  refine ⟨hT, fun v => ?_⟩
  let b := hT.eigenvectorBasis rfl
  rw [← b.sum_inner_mul_inner, map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hb : T (b i) = (hT.eigenvalues rfl i : 𝕜) • b i := hT.apply_eigenvectorBasis rfl i
  have hi : 0 ≤ hT.eigenvalues rfl i := h _ _ (b.orthonormal.ne_zero i) hb
  rw [hT v (b i), hb, inner_smul_right, mul_assoc, RCLike.re_ofReal_mul,
    inner_mul_symm_re_eq_norm]
  positivity

/-- If `S` and `T` are positive and commute, then `S T` is positive. -/
theorem mul_of_commute [FiniteDimensional 𝕜 E] {S T : E →ₗ[𝕜] E} (hS : S.IsPositive)
    (hT : T.IsPositive) (h : S * T = T * S) : (S * T).IsPositive := by
  have hsymm : (S * T).IsSymmetric := by
    intro v w
    change inner 𝕜 (S (T v)) w = inner 𝕜 v ((S * T) w)
    rw [h, hS.isSymmetric, hT.isSymmetric]
    rfl
  refine isPositive_of_eigenvalues hsymm fun a v hv hav => ?_
  by_contra ha
  have ha : a < 0 := not_le.1 ha
  -- the form of `S` at `T v` is `a` times the form of `T` at `v`
  have h1 : 0 ≤ RCLike.re (inner 𝕜 (S (T v)) (T v)) := hS.re_inner_nonneg_left (T v)
  have h2 : S (T v) = (a : 𝕜) • v := hav
  rw [h2, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, ← hT.isSymmetric v v] at h1
  have h3 : 0 ≤ RCLike.re (inner 𝕜 (T v) v) := hT.re_inner_nonneg_left v
  have h4 : RCLike.re (inner 𝕜 (T v) v) = 0 := by nlinarith
  have h5 : inner 𝕜 (T v) v = 0 := by
    have := (RCLike.nonneg_iff.1 (hT.inner_nonneg_left v)).2
    exact RCLike.ext (by simpa using h4) (by simpa using this)
  have h6 := apply_eq_zero hT h5
  rw [h6, map_zero] at h2
  rcases smul_eq_zero.1 h2.symm with h7 | h7
  · exact ha.ne (RCLike.ofReal_eq_zero.1 h7)
  · exact hv h7

/-- The claim `m3`, over the real and over the complex numbers. The product `S * T` is the operator
that sends `v` to `S (T v)`. -/
theorem certificate {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (S T : E →ₗ[𝕜] E) (hS : S.IsPositive) (hT : T.IsPositive) :
    (S * T).IsPositive ↔ S * T = T * S := by
  refine ⟨fun h => LinearMap.ext fun v => ext_inner_right 𝕜 fun w => ?_, mul_of_commute hS hT⟩
  rw [h.isSymmetric v w]
  change inner 𝕜 v (S (T w)) = inner 𝕜 (T (S v)) w
  rw [hT.isSymmetric, hS.isSymmetric]

end Arche.Developments.PreferredRoot.Claim3
