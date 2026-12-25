import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false

namespace Arche.Developments.SameFactor.Claim6

open Module

/-!
Certificate for the claim `m6` of `dev.lin.det.maps.same-factor`, stated in the section
"Two different spaces". A volume on a space with a basis of `n` vectors is an alternating map of
`n` vectors with values in the field.
-/

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {n : ℕ}

/-- Changing the bases multiplies the determinant by an element that is not 0. The element depends
on the bases only, and not on the map. -/
theorem change (b b' : Basis (Fin n) K V) (c c' : Basis (Fin n) K W) :
    ∃ u : K, u ≠ 0 ∧ ∀ T : V →ₗ[K] W,
      (LinearMap.toMatrix b' c' T).det = u * (LinearMap.toMatrix b c T).det := by
  refine ⟨c'.det c * b.det b', mul_ne_zero (c'.isUnit_det c).ne_zero (b.isUnit_det b').ne_zero,
    fun T => ?_⟩
  rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' b c' c T, Matrix.det_mul,
    Matrix.det_mul, Basis.det_apply, Basis.det_apply]
  ring

/-- For a volume `f` on `V` that is not 0 and any volume `g` on `W` there is exactly one factor. -/
theorem factor (hV : finrank K V = n) [FiniteDimensional K V] (T : V →ₗ[K] W)
    (f : V [⋀^Fin n]→ₗ[K] K) (g : W [⋀^Fin n]→ₗ[K] K) (hf : f ≠ 0) : ∃! d : K, ∀ v : Fin n → V, g (fun i => T (v i)) = d * f v := by
  let b : Basis (Fin n) K V := finBasisOfFinrankEq K V hV
  have hb : f b ≠ 0 := (f.map_basis_ne_zero_iff b).2 hf
  refine ⟨g (fun i => T (b i)) / f b, fun v => ?_, fun d hd => ?_⟩
  · have h1 := congrArg (fun h => h v) ((g.compLinearMap T).eq_smul_basis_det b)
    have h2 := congrArg (fun h => h v) (f.eq_smul_basis_det b)
    change g (fun i => T (v i)) = g (fun i => T (b i)) * b.det v at h1
    change f v = f b * b.det v at h2
    rw [h1, h2]
    field_simp
  · rw [hd b, mul_div_cancel_right₀ _ hb]

/-- The claim `m6`. -/
theorem certificate :
    (∀ (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      [FiniteDimensional K V] [FiniteDimensional K W] (n : ℕ),
      finrank K V = n → finrank K W = n →
      -- a change of the bases multiplies the determinant by an element that is not 0
      (∀ (b b' : Basis (Fin n) K V) (c c' : Basis (Fin n) K W), ∃ u : K, u ≠ 0 ∧
        ∀ T : V →ₗ[K] W,
          (LinearMap.toMatrix b' c' T).det = u * (LinearMap.toMatrix b c T).det) ∧
      -- whether the determinant is 0 does not depend on the bases
      (∀ (T : V →ₗ[K] W) (b b' : Basis (Fin n) K V) (c c' : Basis (Fin n) K W),
        (LinearMap.toMatrix b' c' T).det = 0 ↔ (LinearMap.toMatrix b c T).det = 0) ∧
      -- for volumes that are not 0 there is exactly one factor
      (∀ (T : V →ₗ[K] W) (f : V [⋀^Fin n]→ₗ[K] K) (g : W [⋀^Fin n]→ₗ[K] K), f ≠ 0 → g ≠ 0 →
        ∃! d : K, ∀ v : Fin n → V, g (fun i => T (v i)) = d * f v)) ∧
    -- the identity of the rational numbers: the bases 1 and 1, and the bases 1 and 2
    (∃ e₁ e₂ : Basis (Fin 1) ℚ ℚ, e₁ 0 = 1 ∧ e₂ 0 = 2 ∧
      (LinearMap.toMatrix e₁ e₁ (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).det = 1 ∧
      (LinearMap.toMatrix e₁ e₂ (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).det = 1 / 2) := by
  constructor
  · intro K V W _ _ _ _ _ _ _ n hV _
    refine ⟨change, fun T b b' c c' => ?_, fun T f g hf _ => factor hV T f g hf⟩
    obtain ⟨u, hu, h⟩ := change b b' c c'
    rw [h T, mul_eq_zero, or_iff_right hu]
  · let e₁ : Basis (Fin 1) ℚ ℚ := Basis.singleton (Fin 1) ℚ
    let e₂ : Basis (Fin 1) ℚ ℚ := e₁.unitsSMul fun _ => Units.mk0 2 two_ne_zero
    have h1 : e₁ 0 = 1 := Basis.singleton_apply _ _ _
    have h2 : e₂ 0 = 2 := by
      rw [Basis.unitsSMul_apply, h1]
      change (2 : ℚ) • (1 : ℚ) = 2
      norm_num
    refine ⟨e₁, e₂, h1, h2, by rw [LinearMap.toMatrix_id, Matrix.det_one], ?_⟩
    rw [Matrix.det_fin_one, LinearMap.toMatrix_apply, LinearMap.id_apply, h1]
    have h : (1 : ℚ) = (1 / 2 : ℚ) • e₂ 0 := by rw [h2]; norm_num
    have hr : e₂.repr 1 = (1 / 2 : ℚ) • Finsupp.single 0 1 := by
      rw [← e₂.repr_self, ← map_smul, ← h]
    rw [hr]
    simp

end Arche.Developments.SameFactor.Claim6
