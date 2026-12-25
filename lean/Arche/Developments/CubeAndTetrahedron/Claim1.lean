import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Developments.CubeAndTetrahedron.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.tensors.rings.cube-and-tetrahedron`,
stated in the section "A quantity that no cut changes".

Lengths are real numbers. Angles are the elements of `ℝ ⧸ AddSubgroup.zmultiples Real.pi`, and
`⊗[ℤ]` is the tensor product of abelian groups. Not a rational multiple of `π` means
`∀ q : ℚ, t ≠ q * π`.
-/

open scoped TensorProduct

/-- The group of angles: the real numbers, where the multiples of `π` by integers count as `0`. -/
abbrev Angle : Type := ℝ ⧸ AddSubgroup.zmultiples Real.pi

/-- The angle given by the real number `t`. -/
noncomputable def angle (t : ℝ) : Angle := QuotientAddGroup.mk t

theorem angle_sub (s t : ℝ) : angle (s - t) = angle s - angle t := rfl

theorem angle_nsmul (n : ℕ) (t : ℝ) : n • angle t = angle (n • t) := rfl

/-- A flat angle counts as `0`. -/
theorem angle_pi : angle Real.pi = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)

/-- If `t` is not a rational multiple of `π`, some homomorphism on the tensor product of lengths
and angles sends every `l ⊗ t` to `l * r`, with one real number `r` that is not `0`. -/
theorem exists_hom {t : ℝ} (ht : ∀ q : ℚ, t ≠ q * Real.pi) :
    ∃ (σ : ℝ ⊗[ℤ] Angle →ₗ[ℤ] ℝ) (r : ℝ), r ≠ 0 ∧ ∀ l : ℝ, σ (l ⊗ₜ angle t) = l * r := by
  have hmem : t ∉ Submodule.span ℚ {Real.pi} := by
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h
    exact ht q (by rw [← hq, Rat.smul_def])
  obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_notMem hmem
  have hpi : g Real.pi = 0 := hker (Submodule.mem_span_singleton_self _)
  let g' : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp g.toAddMonoidHom
  have hle : AddSubgroup.zmultiples Real.pi ≤ g'.ker := by
    rw [AddSubgroup.zmultiples_le]
    change ((g Real.pi : ℚ) : ℝ) = 0
    rw [hpi, Rat.cast_zero]
  let h : Angle →+ ℝ := QuotientAddGroup.lift _ g' hle
  refine ⟨(LinearMap.mul' ℤ ℝ) ∘ₗ TensorProduct.map LinearMap.id h.toIntLinearMap,
    ((g t : ℚ) : ℝ), Rat.cast_ne_zero.2 hg, fun l => ?_⟩
  rfl

/-- A positive multiple of `l ⊗ t` is not `0` if `l` is not `0` and `t` is not a rational multiple
of `π`. -/
theorem nsmul_tmul_ne_zero {t : ℝ} (ht : ∀ q : ℚ, t ≠ q * Real.pi) {l : ℝ} (hl : l ≠ 0) {k : ℕ}
    (hk : k ≠ 0) : k • (l ⊗ₜ[ℤ] angle t) ≠ 0 := by
  obtain ⟨σ, r, hr, hσ⟩ := exists_hom ht
  intro h
  have h1 := congrArg σ h
  rw [map_nsmul, hσ, map_zero, nsmul_eq_mul] at h1
  exact mul_ne_zero (Nat.cast_ne_zero.2 hk) (mul_ne_zero hl hr) h1

/-- The claim `m1`. -/
theorem certificate :
    -- a flat angle gives 0
    (∀ l : ℝ, l ⊗ₜ[ℤ] angle Real.pi = 0) ∧
    -- the cube
    (∀ a : ℝ, 12 • (a ⊗ₜ[ℤ] angle (Real.pi / 2)) = 0) ∧
    -- six edges with an angle that is not a rational multiple of `π`
    (∀ t : ℝ, (∀ q : ℚ, t ≠ q * Real.pi) → ∀ b : ℝ, b ≠ 0 → 6 • (b ⊗ₜ[ℤ] angle t) ≠ 0) := by
  refine ⟨fun l => by rw [angle_pi, TensorProduct.tmul_zero], fun a => ?_,
    fun t ht b hb => nsmul_tmul_ne_zero ht hb (by norm_num)⟩
  have h : 2 • angle (Real.pi / 2) = 0 := by
    rw [angle_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, angle_pi]
  rw [show (12 : ℕ) = 6 * 2 from rfl, mul_smul, ← TensorProduct.tmul_smul, h,
    TensorProduct.tmul_zero, smul_zero]

end Arche.Developments.CubeAndTetrahedron.Claim1
