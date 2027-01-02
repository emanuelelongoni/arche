import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Perturb

open Matrix Module

variable {ι : Type*} [LinearOrder ι]

/-- Pick one fresh value in each prescribed open disc. -/
private theorem fresh (a : ι → ℂ) {d : ℝ} (hd : 0 < d) (s : Finset ι) :
    ∃ b : ι → ℂ, Set.InjOn b (s : Set ι) ∧
      ∀ i ∈ s, b i ≠ a i ∧ ‖b i - a i‖ < d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb,hnear⟩ := ih
    have hinf := infinite_of_mem_nhds (a i) (Metric.ball_mem_nhds _ hd)
    obtain ⟨z, hz, hnew⟩ := hinf.exists_notMem_finite
      (((s.finite_toSet).image b).insert (a i))
    rw [Set.mem_insert_iff, not_or] at hnew
    rw [Metric.mem_ball, dist_eq_norm] at hz
    let c := Function.update b i z
    have hc (j : ι) (hj : j ∈ s) : c j = b j :=
      Function.update_of_ne (by rintro rfl; exact hi hj) _ _
    have hci : c i = z := Function.update_self ..
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hi)]
      constructor
      · intro j hj k hk he
        rw [hc j hj, hc k hk] at he
        exact hb hj hk he
      · rintro ⟨j,hj,he⟩
        rw [hc j hj,hci] at he
        exact hnew.2 ⟨j,hj,he⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hs
      · rw [hci]
        exact ⟨hnew.1, hz⟩
      · rw [hc j hs]
        exact hnear j hs

variable [Fintype ι]

/-- Every upper triangular matrix, including the empty one, admits the
specified perturbation. The new diagonal indexes a basis of eigenvectors. -/
theorem m3 (J : Matrix ι ι ℂ) (hJ : J.IsUpperTriangular)
    {d : ℝ} (hd : 0 < d) :
    ∃ A : Matrix ι ι ℂ, A.IsUpperTriangular ∧
      (∀ i j, i ≠ j → A i j = J i j) ∧
      (∀ i, A i i ≠ J i i ∧ ‖A i i - J i i‖ < d) ∧
      Function.Injective (fun i => A i i) ∧
      (∀ i, Module.End.HasEigenvalue A.mulVecLin (A i i)) ∧
      ∃ B : Basis ι ℂ (ι → ℂ), ∀ i, Module.End.HasEigenvector A.mulVecLin (A i i) (B i) := by
  obtain ⟨b, hb, hnear⟩ := fresh (fun i => J i i) hd Finset.univ
  let A : Matrix ι ι ℂ := Matrix.of fun i j => if i = j then b i else J i j
  have hdiag (i : ι) : A i i = b i := by simp [A]
  have hoff (i j : ι) (hij : i ≠ j) : A i j = J i j := by simp [A, hij]
  have hA : A.IsUpperTriangular := by
    intro i j h
    rw [hoff i j (ne_of_gt (show j < i from h))]
    exact hJ h
  have hinj : Function.Injective (fun i => A i i) := by
    intro i j h
    change A i i = A j j at h
    rw [hdiag, hdiag] at h
    exact hb (Finset.mem_univ _) (Finset.mem_univ _) h
  have hev (i : ι) : Module.End.HasEigenvalue A.mulVecLin (A i i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
      Matrix.charpoly_of_isUpperTriangular A hA, Polynomial.isRoot_prod]
    exact ⟨i, Finset.mem_univ _, by simp⟩
  refine ⟨A, hA, hoff, fun i => by rw [hdiag]; exact hnear _ (Finset.mem_univ _),
    hinj, hev, ?_⟩
  choose v hv using fun i => (hev i).exists_hasEigenvector
  have hli := Module.End.eigenvectors_linearIndependent' A.mulVecLin _ hinj v hv
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hli (by simp), ?_⟩
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv

end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Perturb
