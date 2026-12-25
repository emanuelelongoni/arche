import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit false

namespace Arche.Developments.TestsForAnEquation.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.spectral.adjoint.tests-for-an-equation`, stated in the
problem "What stays the same in the long run".
-/

open Matrix

section Operators

variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
  [FiniteDimensional K V]

/-- If `T` maps `U` into itself, then `T*` maps the perpendicular space of `U` into itself. -/
theorem perp_invariant (T : V →ₗ[K] V) (U : Submodule K V) (h : ∀ u ∈ U, T u ∈ U) :
    ∀ w ∈ Uᗮ, T.adjoint w ∈ Uᗮ := by
  intro w hw u hu
  rw [LinearMap.adjoint_inner_right]
  exact hw _ (h u hu)

/-- The kernels of an operator and of its adjoint have the same dimension. -/
theorem finrank_ker_adjoint (T : V →ₗ[K] V) :
    Module.finrank K (LinearMap.ker T.adjoint) = Module.finrank K (LinearMap.ker T) := by
  rw [← LinearMap.orthogonal_range]
  have h1 := (LinearMap.range T).finrank_add_finrank_orthogonal
  have h2 := T.finrank_range_add_finrank_ker
  omega

/-- A number is an eigenvalue of `T` if and only if its conjugate is one of `T*`. -/
theorem eigenvalue_iff (T : Module.End K V) (μ : K) :
    Module.End.HasEigenvalue T μ ↔ Module.End.HasEigenvalue (LinearMap.adjoint T) (star μ) := by
  have key : LinearMap.adjoint (T - μ • (1 : Module.End K V)) =
      LinearMap.adjoint T - star μ • (1 : Module.End K V) := by
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      LinearMap.adjoint_inner_left]
  have h := finrank_ker_adjoint (T - μ • (1 : Module.End K V))
  rw [key] at h
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, Module.End.eigenspace_def,
    Module.End.eigenspace_def, ne_eq, ne_eq, ← Submodule.finrank_eq_zero (R := K),
    ← Submodule.finrank_eq_zero (R := K), h]

end Operators

/-- The matrix of the last part of the problem. -/
noncomputable def P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 5, 4 / 5]

/-- The claim `m3`. -/
theorem certificate :
    (∀ {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
        [FiniteDimensional K V] (T : V →ₗ[K] V),
      -- `T` maps `U` into itself if and only if `T*` maps the perpendicular space into itself
      (∀ U : Submodule K V, (∀ u ∈ U, T u ∈ U) ↔ ∀ w ∈ Uᗮ, T.adjoint w ∈ Uᗮ) ∧
      -- the eigenvalues of `T*` are the conjugates of those of `T`
      (∀ μ : K, (∃ v, v ≠ 0 ∧ T v = μ • v) ↔ ∃ w, w ≠ 0 ∧ T.adjoint w = star μ • w)) ∧
    -- if each row of `P` has the sum `1`, there is `w ≠ 0` with `Pᵀ w = w`
    (∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → (∀ i, ∑ j, P i j = 1) →
      ∃ w, w ≠ 0 ∧ Pᵀ *ᵥ w = w) ∧
    -- the example
    (∀ w : Fin 2 → ℝ, (w 0 + w 1 = 1 ∧ P₂ᵀ *ᵥ w = w) ↔ w = ![2 / 7, 5 / 7]) := by
  refine ⟨fun {K V} _ _ _ _ T => ⟨fun U => ⟨perp_invariant T U, fun h u hu => ?_⟩, fun μ => ?_⟩, ?_, ?_⟩
  · have h1 := perp_invariant T.adjoint Uᗮ h
    rw [LinearMap.adjoint_adjoint, Submodule.orthogonal_orthogonal] at h1
    exact h1 u hu
  · have h := eigenvalue_iff T μ
    have e : ∀ (S : Module.End K V) (ν : K), Module.End.HasEigenvalue S ν ↔
        ∃ v, v ≠ 0 ∧ S v = ν • v := fun S ν =>
      ⟨fun hS => let ⟨v, hv⟩ := hS.exists_hasEigenvector; ⟨v, hv.2, hv.apply_eq_smul⟩,
        fun ⟨v, h0, hv⟩ => Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.2 hv, h0⟩⟩
    rwa [e, e] at h
  · intro n P hn hP
    have h1 : (P - 1).det = 0 := by
      refine exists_mulVec_eq_zero_iff.1 ⟨fun _ => 1, fun h => ?_, ?_⟩
      · exact one_ne_zero (congrFun h ⟨0, hn⟩)
      · rw [sub_mulVec, one_mulVec, sub_eq_zero]
        funext i
        simpa [mulVec, dotProduct] using hP i
    rw [← det_transpose] at h1
    obtain ⟨w, h0, hw⟩ := exists_mulVec_eq_zero_iff.2 h1
    refine ⟨w, h0, ?_⟩
    rwa [transpose_sub, transpose_one, sub_mulVec, one_mulVec, sub_eq_zero] at hw
  · intro w
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := congrFun h2 0
      simp only [P₂, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply, of_apply,
        cons_val] at h3
      funext i
      fin_cases i
      · simp
        linarith
      · simp
        linarith
    · rintro rfl
      refine ⟨by norm_num, funext fun i => ?_⟩
      fin_cases i <;> simp [P₂, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

end Arche.Developments.TestsForAnEquation.Claim3
