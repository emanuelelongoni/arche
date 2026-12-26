import Arche.Lessons.SingularValues.Consequences

open Matrix Module
open scoped Matrix.Norms.L2Operator
open Arche.Lessons.SingularValues.Existence
open Arche.Lessons.SingularValues.Consequences (gram lengthSq lowRank)
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms2.Signs

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def Near (A : Mat n) := ∃ B : Mat n, ¬ IsUnit B ∧ ‖A - B‖ ≤ 1 / 100

private lemma injective (A : Mat n) :
    Function.Injective A.toEuclideanLin ↔ IsUnit A := by
  rw [← mulVec_injective_iff_isUnit]
  constructor
  · intro h x y e
    exact congrArg WithLp.ofLp (h (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y)
      (congrArg (WithLp.toLp 2) e))
  · intro h x y e
    exact congrArg (WithLp.toLp 2) (h (a₁ := x.ofLp) (a₂ := y.ofLp) (congrArg WithLp.ofLp e))

private lemma rank_le (A : Mat (n+1)) :
    finrank ℝ A.toEuclideanLin.range ≤ n ↔ ¬ IsUnit A := by
  rw [← injective, ← LinearMap.ker_eq_bot]
  have h := A.toEuclideanLin.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at h
  rw [← Submodule.finrank_eq_zero]
  omega

theorem distance (A : Mat (n+1)) (d : SVD A.toEuclideanLin (n+1) (n+1)) :
    IsLeast {r : ℝ | ∃ B : Mat (n+1), ¬ IsUnit B ∧ ‖A - B‖ = r} (d.σ (Fin.last n)) ∧
    ∀ x : E (n+1), d.σ (Fin.last n) * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  obtain ⟨B, -, rank, norm, least⟩ := lowRank d n
  rw [dif_pos (Nat.lt_succ_self _)] at norm
  constructor
  · refine ⟨⟨Matrix.toEuclideanLin.symm B, ?_, ?_⟩, ?_⟩
    · rw [← rank_le, LinearEquiv.apply_symm_apply]
      exact rank
    · rw [l2_opNorm_def, LinearEquiv.trans_apply, map_sub, LinearEquiv.apply_symm_apply]
      exact norm
    · rintro _ ⟨C, hC, rfl⟩
      rw [l2_opNorm_def, LinearEquiv.trans_apply, map_sub]
      exact norm.ge.trans (least _ ((rank_le C).mpr hC))
  · intro x
    apply (sq_le_sq₀ (mul_nonneg (d.nn _) (norm_nonneg _)) (norm_nonneg _)).mp
    rw [lengthSq d.v d.σ (gram d), mul_pow, ← d.v.sum_sq_norm_inner_right x, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (d.nn _) (d.anti (Fin.le_last i)) _) (sq_nonneg _)

theorem short (A : Mat n) (x : E n) (hx : x ≠ 0)
    (h : ‖A.toEuclideanLin x‖ ≤ 1 / 100 * ‖x‖) : Near A := by
  cases n with
  | zero => exact (hx (Subsingleton.elim _ _)).elim
  | succ n =>
    obtain ⟨d, _⟩ := maximising A.toEuclideanLin finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    obtain ⟨⟨⟨B, hB, e⟩, _⟩, bound⟩ := distance A d
    exact ⟨B, hB, e.le.trans (le_of_mul_le_mul_right ((bound x).trans h) (norm_pos_iff.mpr hx))⟩

theorem inverse (A : Mat n) (hA : IsUnit A) (y : E n) (hy : y ≠ 0)
    (h : ‖(A⁻¹).toEuclideanLin y‖ = 200 * ‖y‖) :
    ∃ x : E n, x ≠ 0 ∧ A.toEuclideanLin x = y ∧
      ‖A.toEuclideanLin x‖ = 1 / 200 * ‖x‖ ∧ Near A := by
  let x := (A⁻¹).toEuclideanLin y
  have e : A.toEuclideanLin x = y := by
    change ((A.toEuclideanLin ∘ₗ (A⁻¹).toEuclideanLin) y) = y
    rw [toEuclideanLin, ← toLpLin_mul_same, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA),
      toLpLin_one, LinearMap.id_apply]
  have ne : x ≠ 0 := fun h0 => hy (by rw [← e,h0,map_zero])
  have eq : ‖A.toEuclideanLin x‖ = 1 / 200 * ‖x‖ := by rw [e]; unfold x; rw [h]; ring
  exact ⟨x, ne, e, eq, short A x ne (by linarith [norm_nonneg x])⟩
