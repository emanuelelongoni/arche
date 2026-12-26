import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

open Module Module.End

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Stretch

/-- The shifted map is invertible. The sharp bound on its inverse holds
also when several eigenvalues are equally near the shift. -/
theorem m2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric)
    (μ : ℝ) (hμ : ¬ HasEigenvalue A μ) :
    ∃ (S : E ≃ₗ[ℝ] E) (l : ℝ), (∀ x, S x = A x - μ • x) ∧
      HasEigenvalue A l ∧ (∀ r, HasEigenvalue A r → |l - μ| ≤ |r - μ|) ∧
      (∀ x, ‖S.symm x‖ ≤ (1 / |l - μ|) * ‖x‖) ∧
      (∀ r, |r - μ| = |l - μ| → ∀ x, A x = r • x →
        ‖S.symm x‖ = (1 / |l - μ|) * ‖x‖) := by
  let T := A - μ • LinearMap.id
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    change A x - μ • x = 0 at hx
    by_contra hn
    exact hμ (hasEigenvalue_of_hasEigenvector (x := x)
      ⟨mem_eigenspace_iff.mpr (sub_eq_zero.mp hx), hn⟩)
  let S := LinearEquiv.ofInjectiveEndo T inj
  have hs (x) : S x = A x - μ • x := rfl
  let n := finrank ℝ E
  have hn : finrank ℝ E = n := rfl
  have : Nonempty (Fin n) := ⟨⟨0, finrank_pos⟩⟩
  let e := hA.eigenvectorBasis hn
  let a := hA.eigenvalues hn
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image (fun i => |a i - μ|) Finset.univ_nonempty
  have hv : HasEigenvalue A (a j) := hA.hasEigenvalue_eigenvalues hn j
  have hp : 0 < |a j - μ| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hμ (h ▸ hv)))
  refine ⟨S, a j, hs, hv, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq hn hr
    change a i = r at hi
    rw [← hi]
    exact hj i (Finset.mem_univ _)
  · intro x
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp]
    obtain ⟨y, rfl⟩ := S.surjective x
    rw [S.symm_apply_apply, ← e.repr.norm_map y, ← e.repr.norm_map (S y)]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have he : e.repr (S y) i = (a i - μ) * e.repr y i := by
      rw [hs, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, sub_mul]
      exact congrArg (· - μ * e.repr y i) (hA.eigenvectorBasis_apply_self_apply hn y i)
    rw [he, norm_mul, Real.norm_eq_abs (a i - μ), mul_comm |a i - μ|, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (hj i (Finset.mem_univ _)) 2)
      (sq_nonneg _)
  · intro r hr x hx
    have h : S x = (r - μ) • x := by rw [hs, hx, sub_smul]
    have h' := congrArg S.symm h
    rw [S.symm_apply_apply, map_smul] at h'
    have hh := congrArg norm h'
    rw [norm_smul, Real.norm_eq_abs, hr] at hh
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff hp.ne', mul_comm]
    exact hh.symm

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Stretch
