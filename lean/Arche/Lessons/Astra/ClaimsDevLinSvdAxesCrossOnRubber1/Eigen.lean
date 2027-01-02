import Mathlib
import Arche.Lessons.SingularValues.Gram
import Arche.Lessons.SingularValues.Consequences

open Matrix Polynomial
open scoped Matrix ComplexOrder
open Arche.Lessons.SingularValues

namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Eigen

variable {n : ℕ}

lemma stretch [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℂ)
    (s : ℝ) (hs : ∀ t ∈ (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖), t ≤ s)
    (x : EuclideanSpace ℂ (Fin n)) : ‖A.toEuclideanLin x‖ ≤ s * ‖x‖ := by
  have P := posSemidef_conjTranspose_mul_self A
  let H := P.isHermitian
  let d (i : Fin n) := Real.sqrt (H.eigenvalues i)
  have bd (i) : 0 ≤ d i ∧ d i ≤ s := by
    refine ⟨Real.sqrt_nonneg _, hs _ ?_⟩
    rw [H.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    refine Multiset.mem_map.mpr ⟨i, by simp, ?_⟩
    simp [d, abs_of_nonneg (P.eigenvalues_nonneg i)]
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  refine Consequences.upper H.eigenvectorBasis d ?_ ((bd i).1.trans (bd i).2) bd x
  intro j
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← mul_apply_eq_comp,
    ← show (Aᴴ * A).toEuclideanLin = Aᴴ.toEuclideanLin * A.toEuclideanLin from
      Matrix.toLpLin_mul 2 2 2 _ _, show d j ^ 2 = H.eigenvalues j from
        Real.sq_sqrt (P.eigenvalues_nonneg j)]
  apply WithLp.ofLp_injective
  simpa only [toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    using H.mulVec_eigenvectorBasis j

theorem upper (A : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) (hl : l ∈ A.charpoly.roots)
    (s : ℝ) (hs : ∀ t ∈ (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖), t ≤ s) :
    ‖l‖ ≤ s := by
  have he : Module.End.HasEigenvalue A.toEuclideanLin l := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, toEuclideanLin_eq_toLin_orthonormal,
      charpoly_toLin]
    exact (Polynomial.mem_roots (A.charpoly_monic.ne_zero)).mp hl
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  have : Nonempty (Fin n) := by
    by_contra! h
    exact hx.2 (Subsingleton.elim _ _)
  have h := stretch A s hs x
  rw [hx.apply_eq_smul, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hx.2)

theorem orthogonal (A : Matrix (Fin n) (Fin n) ℂ)
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (d : Fin n → ℂ)
    (hd : ∀ i, A.toEuclideanLin (b i) = d i • b i) :
    (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = A.charpoly.roots.map norm := by
  have diag : LinearMap.toMatrix b.toBasis b.toBasis A.toEuclideanLin = diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, diagonal_apply]
    by_cases h : i = j <;> simp [hd, h]
  have mul (B D : Matrix (Fin n) (Fin n) ℂ) :
      (B * D).toEuclideanLin = B.toEuclideanLin * D.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 B D
  have cd : (diagonal d)ᴴ = diagonal (fun i => star (d i)) := by
    ext i j
    by_cases h : i = j <;> simp [h,eq_comm]
  have : IsStarNormal A := by
    constructor
    change Aᴴ * A = A * Aᴴ
    apply Matrix.toEuclideanLin.injective
    apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
    rw [mul, mul, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.toMatrix_mul,
      LinearMap.toMatrix_mul, LinearMap.toMatrix_adjoint, diag, cd,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  exact Gram.normal A

theorem shear :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1,100;0,1]
    A.charpoly.roots = {1,1} ∧ ∃ a b : ℝ,
      (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = {a,b} ∧
      100 < a ∧ 0 < b ∧ b < 1 / 100 := by
  intro A
  constructor
  · have h : A.charpoly = (X - C 1)^2 := by
      simp [A, charpoly_fin_two, trace, Fin.sum_univ_two, det_fin_two]
      ring
    rw [h, roots_pow, roots_X_sub_C]
    simp [two_smul]
  let S := (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖)
  have hc : S.card = 2 := by
    simp [S, (posSemidef_conjTranspose_mul_self A).isHermitian.roots_charpoly_eq_eigenvalues]
  obtain ⟨a,b,hab⟩ := Multiset.card_eq_two.mp hc
  obtain ⟨u,v,huv,hvu⟩ : ∃ u v : ℝ, S = {u,v} ∧ v ≤ u := by
    rcases le_total b a with h|h
    · exact ⟨a,b,hab,h⟩
    · exact ⟨b,a,hab.trans (Multiset.pair_comm _ _),h⟩
  have hS (t) (ht : t ∈ S) : t ≤ u := by
    simp [huv] at ht
    rcases ht with rfl|rfl <;> first | exact le_rfl | assumption
  let x : EuclideanSpace ℂ (Fin 2) := !₂[0,1]
  have hx : ‖x‖ = 1 := by simp [x, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hy : ‖A.toEuclideanLin x‖ ^ 2 = 10001 := by
    norm_num [EuclideanSpace.norm_sq_eq, x, A, Fin.sum_univ_two, toLpLin_apply, mulVec, dotProduct]
  have h := stretch A u hS x
  rw [hx, mul_one] at h
  have hu : 100 < u := by nlinarith [norm_nonneg (A.toEuclideanLin x)]
  have hp : S.prod = ‖A.det‖ := (Gram.products A).1
  simp [huv, A, det_fin_two] at hp
  refine ⟨u,v,huv,hu,?_,?_⟩
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Eigen
