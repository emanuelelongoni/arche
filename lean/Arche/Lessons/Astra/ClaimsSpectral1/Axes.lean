import Arche.Lessons.Spectral.Commuting
import Arche.Drills.Claims.PerpendicularAxes
namespace Arche.Lessons.Astra.ClaimsSpectral1.Axes
open Matrix Module Arche.Lessons.Spectral.Commuting
open scoped RealInnerProductSpace
variable {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)

theorem shared (ha : A.IsSymm) (hb : B.IsSymm) :
    A * B = B * A ↔ ∃ q : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ i, (∃ r : ℝ, A.toEuclideanLin (q i) = r • q i) ∧
        ∃ s : ℝ, B.toEuclideanLin (q i) = s • q i := by
  let e := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← e.injective.eq_iff, map_mul,map_mul]
  constructor
  · intro h
    let F := fun i : Bool => if i then e A else e B
    have sym (i : Bool) : (F i).IsSymmetric := by
      cases i
      · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (show B.IsHermitian from hb)
      · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (show A.IsHermitian from ha)
    have com (i j : Bool) : Commute (F i) (F j) := by
      cases i <;> cases j
      · exact Commute.refl _
      · exact h.symm
      · exact h
      · exact Commute.refl _
    obtain ⟨b,hb'⟩ := commuting F sym com
    let r := finCongr (show finrank ℝ (EuclideanSpace ℝ (Fin n)) = n by simp)
    refine ⟨b.reindex r,fun i => ?_⟩
    rw [OrthonormalBasis.reindex_apply]
    exact ⟨hb' _ true,hb' _ false⟩
  · rintro ⟨q,hq⟩
    apply q.toBasis.ext
    intro i
    obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := hq i
    change e A (e B (q i)) = e B (e A (q i))
    change e A (q i) = _ at hr
    change e B (q i) = _ at hs
    rw [hs,hr,map_smul,map_smul,hr,hs,smul_comm]

theorem sums (ha : A.IsSymm) (q : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (∑ i, ⟪q i,A.toEuclideanLin (q i)⟫) = ∑ i, A i i ∧
    (∑ i, ∑ j, ⟪q i,A.toEuclideanLin (q j)⟫ ^ 2) = ∑ i, ∑ j, A i j ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let T := A.toEuclideanLin
  have h : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (show A.IsHermitian from ha)
  have coord (i j : Fin n) : ⟪b i,T (b j)⟫ = A i j := by
    rw [show b = EuclideanSpace.basisFun (Fin n) ℝ from rfl, EuclideanSpace.basisFun_inner]
    simp [T, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
  have tr (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
      (∑ i, ∑ j, ⟪u i,T (u j)⟫ ^ 2) = LinearMap.trace ℝ _ (T.comp T) := by
    rw [Finset.sum_comm,LinearMap.trace_eq_sum_inner _ u]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Arche.Drills.Claims.PerpendicularAxes.norm_eq, LinearMap.comp_apply, h (u j) (T (u j))]
  change (∑ i, ⟪q i,T (q i)⟫) = _ ∧ (∑ i, ∑ j, ⟪q i,T (q j)⟫ ^ 2) = _
  simp_rw [← coord]
  rw [tr,tr,← LinearMap.trace_eq_sum_inner,← LinearMap.trace_eq_sum_inner]
  exact ⟨rfl,rfl⟩

end Arche.Lessons.Astra.ClaimsSpectral1.Axes
