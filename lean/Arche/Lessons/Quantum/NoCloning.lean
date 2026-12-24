import Arche.Lessons.Quantum.Shared

/-! ana.quantum.no-cloning.proof. -/

open Matrix
open Arche.Lessons.Quantum.Shared

noncomputable section
namespace Arche.Lessons.Quantum.NoCloning

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- A linear map that preserves inner products. -/
def Preserves (U : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) : Prop :=
  ∀ x y, star (U x) ⬝ᵥ U y = star x ⬝ᵥ y

theorem cauchy {k k' : κ → ℂ} (hk : IsUnitVec k) (hk' : IsUnitVec k') : ‖star k ⬝ᵥ k'‖ ≤ 1 := by
  have e (x y : κ → ℂ) : star x ⬝ᵥ y = inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have n {x : κ → ℂ} (h : IsUnitVec x) : ‖WithLp.toLp 2 x‖ = 1 := by
    have : (‖WithLp.toLp 2 x‖ : ℂ) ^ 2 = 1 := by
      rw [← h, e, inner_self_eq_norm_sq_to_K]
      rfl
    have : ‖WithLp.toLp 2 x‖ ^ 2 = 1 := by exact_mod_cast this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  rw [e]
  exact (norm_inner_le_norm _ _).trans (by rw [n hk, n hk', one_mul])

/-- Step 1. The inner product `z` would satisfy `z = z² ⟨k, k'⟩`. -/
theorem no_copy {v w : ι → ℂ} (h0 : 0 < ‖star v ⬝ᵥ w‖) (h1 : ‖star v ⬝ᵥ w‖ < 1) :
    ¬ ∃ (U : (ι → ℂ) →ₗ[ℂ] (ι × ι × κ → ℂ)) (k k' : κ → ℂ), Preserves U ∧
      IsUnitVec k ∧ IsUnitVec k' ∧ U v = tmul v (tmul v k) ∧ U w = tmul w (tmul w k') := by
  rintro ⟨U, k, k', hU, hk, hk', hv, hw⟩
  have z := hU v w
  rw [hv, hw, dot_tmul, dot_tmul, ← mul_assoc] at z
  have le : ‖star v ⬝ᵥ w‖ ≤ ‖star v ⬝ᵥ w‖ * ‖star v ⬝ᵥ w‖ := by
    conv_lhs => rw [← z, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (cauchy hk hk')
  nlinarith

/-- The map with `e_i ↦ e_i ⊗ e_i`. -/
def copy (e : ι → ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (ι × ι → ℂ) where
  toFun x := ∑ i, (star (e i) ⬝ᵥ x) • tmul (e i) (e i)
  map_add' x y := by simp only [dotProduct_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [dotProduct_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

variable [DecidableEq ι]

theorem copy_basis {e : ι → ι → ℂ} (h : Orthonormal e) (i : ι) : copy e (e i) = tmul (e i) (e i) := by
  change ∑ j, (star (e j) ⬝ᵥ e i) • tmul (e j) (e j) = _
  simp [h _ i]

/-- The vectors `e_i ⊗ e_i` are orthonormal, so the map preserves inner products. -/
theorem copy_preserves {e : ι → ι → ℂ} (h : Orthonormal e) : Preserves (copy e) := by
  have hh : Orthonormal fun i => tmul (e i) (e i) := by
    intro i j
    rw [dot_tmul, h]
    split <;> simp
  intro x y
  conv_rhs => rw [expand h rfl x, expand h rfl y, dot_sum h]
  exact dot_sum hh _ _

/-- `(e_a ⊗ e_a + e_b ⊗ e_b) / √2` is not a product: its coordinates in the basis are those of the
example ana.quantum.eg-qubit. -/
theorem not_product_basis {e : ι → ι → ℂ} (h : Orthonormal e) {a b : ι} (hab : a ≠ b)
    (v w : ι → ℂ) : rt⁻¹ • (tmul (e a) (e a) + tmul (e b) (e b)) ≠ tmul v w := by
  intro eq
  refine not_product hab (inv_ne_zero rt_ne)
    ⟨fun i => star (e i) ⬝ᵥ v, fun i => star (e i) ⬝ᵥ w, ?_⟩
  ext ⟨i, j⟩
  have := congrArg (star (tmul (e i) (e j)) ⬝ᵥ ·) eq
  simp only [dotProduct_smul, dotProduct_add, dot_tmul, h i, h j] at this
  simpa [tmul, Pi.single_apply] using this

/-- ana.quantum.no-cloning.proof. The first part for arbitrary spaces `H`, `K`; the second part for any
orthonormal basis `e` and two different indices. -/
theorem no_cloning :
    (∀ v w : ι → ℂ, IsUnitVec v → IsUnitVec w → 0 < ‖star v ⬝ᵥ w‖ → ‖star v ⬝ᵥ w‖ < 1 →
      ¬ ∃ (U : (ι → ℂ) →ₗ[ℂ] (ι × ι × κ → ℂ)) (k k' : κ → ℂ), Preserves U ∧
        IsUnitVec k ∧ IsUnitVec k' ∧ U v = tmul v (tmul v k) ∧ U w = tmul w (tmul w k')) ∧
    ∀ e : ι → ι → ℂ, Orthonormal e →
      (∃ U : (ι → ℂ) →ₗ[ℂ] (ι × ι → ℂ), Preserves U ∧ ∀ i, U (e i) = tmul (e i) (e i)) ∧
      ∀ U : (ι → ℂ) →ₗ[ℂ] (ι × ι → ℂ), (∀ i, U (e i) = tmul (e i) (e i)) → ∀ a b, a ≠ b →
        (∀ v w, U (rt⁻¹ • (e a + e b)) ≠ tmul v w) ∧
        U (rt⁻¹ • (e a + e b)) ≠ tmul (rt⁻¹ • (e a + e b)) (rt⁻¹ • (e a + e b)) := by
  refine ⟨fun v w _ _ h0 h1 => no_copy h0 h1, fun e h =>
    ⟨⟨copy e, copy_preserves h, copy_basis h⟩, fun U hU a b hab => ?_⟩⟩
  have (v w : ι → ℂ) : U (rt⁻¹ • (e a + e b)) ≠ tmul v w := by
    rw [map_smul, map_add, hU, hU]
    exact not_product_basis h hab v w
  exact ⟨this, this _ _⟩

end Arche.Lessons.Quantum.NoCloning
