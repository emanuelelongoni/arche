import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TiltedEllipse.Claim3

open scoped RealInnerProductSpace

/-!
Certificate for the claim `m3` of `dev.lin.spectral.symmetric.tilted-ellipse`, stated in the section
"One is enough". The space may have any dimension.
-/

/-- If `2 s b + s² c ≤ 0` for all real `s`, then `b = 0`. -/
theorem eq_zero_of_forall {b c : ℝ} (h : ∀ s : ℝ, 2 * s * b + s ^ 2 * c ≤ 0) : b = 0 := by
  by_contra hb
  have hb2 : 0 < b ^ 2 := by positivity
  have hd : 0 < 1 + |c| := by positivity
  -- the small number `s = b / (1 + |c|)`
  have h1 := h (b / (1 + |c|))
  have h2 : 2 * (b / (1 + |c|)) * b + (b / (1 + |c|)) ^ 2 * c
      = b ^ 2 * (2 * (1 + |c|) + c) / (1 + |c|) ^ 2 := by
    field_simp
  rw [h2] at h1
  have h3 : 0 < 2 * (1 + |c|) + c := by linarith [neg_abs_le c, abs_nonneg c]
  exact absurd h1 (not_le.2 (by positivity))

/-- The claim `m3`: at a unit vector where `⟨Tv, v⟩` is largest, `T` multiplies by this value. -/
theorem certificate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (hT : ∀ v w : E, ⟪T v, w⟫ = ⟪v, T w⟫)
    (u : E) (hu : ‖u‖ = 1) (L : ℝ) (hL : L = ⟪T u, u⟫)
    (hmax : ∀ v : E, ⟪T v, v⟫ ≤ L * ⟪v, v⟫) :
    T u = L • u := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have key : ∀ w : E, ⟪T u - L • u, w⟫ = 0 := by
    intro w
    apply eq_zero_of_forall (c := ⟪T w, w⟫ - L * ⟪w, w⟫)
    intro s
    have h := hmax (u + s • w)
    have h1 : ⟪T w, u⟫ = ⟪T u, w⟫ := by rw [hT, real_inner_comm]
    have h2 : ⟪w, u⟫ = ⟪u, w⟫ := real_inner_comm _ _
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h1, h2, huu, ← hL] at h
    rw [inner_sub_left, real_inner_smul_left]
    nlinarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (key _))

end Arche.Developments.TiltedEllipse.Claim3
