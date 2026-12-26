import Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Eigen

namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Bounds
open Matrix
open scoped Matrix ComplexOrder
open Eigen

theorem certificate :
    (let A : Matrix (Fin 2) (Fin 2) ℂ := !![1,100;0,1]
     A.charpoly.roots = {1,1} ∧ ∃ a b : ℝ,
      (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = {a,b} ∧
      100 < a ∧ 0 < b ∧ b < 1 / 100) ∧
    (∀ n (A : Matrix (Fin n) (Fin n) ℂ) (l : ℂ), l ∈ A.charpoly.roots →
      ∃ s : ℝ, IsGreatest {r | r ∈ (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖)} s ∧
        ‖l‖ ≤ s) ∧
    (∀ n (A : Matrix (Fin n) (Fin n) ℂ)
      (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (d : Fin n → ℂ),
      (∀ i, A.toEuclideanLin (b i) = d i • b i) →
      (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = A.charpoly.roots.map norm) := by
  refine ⟨shear, ?_, fun _ => orthogonal⟩
  intro n A l hl
  have he : Module.End.HasEigenvalue A.toEuclideanLin l := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, toEuclideanLin_eq_toLin_orthonormal,
      charpoly_toLin]
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hl
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  obtain ⟨i⟩ : Nonempty (Fin n) := by
    by_contra! h
    exact hx.2 (Subsingleton.elim _ _)
  let t := (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖)
  have ne : t.toFinset.Nonempty := by
    let H := (posSemidef_conjTranspose_mul_self A).isHermitian
    unfold t
    rw [H.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    exact ⟨_, Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)⟩
  have ub : ∀ r ∈ t, r ≤ t.toFinset.max' ne :=
    fun r hr => Finset.le_max' _ r (Multiset.mem_toFinset.mpr hr)
  exact ⟨_, ⟨Multiset.mem_toFinset.mp (Finset.max'_mem _ ne), fun _ => ub _⟩, upper A l hl _ ub⟩
end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Bounds
