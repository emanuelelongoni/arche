import Arche.Lessons.LinearSecond.Transpose

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne1.Companion
open Matrix Polynomial Arche.Lessons.LinearSecond.Transpose Arche.Lessons.ModulesPid.RationalForm
noncomputable section
variable {K : Type*} [Field K]

abbrev comp {f : K[X]} (h : f.Monic) : Matrix (Fin f.natDegree) (Fin f.natDegree) K := companion h

def gram (f : K[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  Matrix.of fun i j => ((X ^ i.val * X ^ j.val) %ₘ f).coeff (f.natDegree - 1)

private lemma gram_apply {f : K[X]} (h : f.Monic) (i j : Fin f.natDegree) :
    gram f i j = cyc h ((AdjoinRoot.powerBasis' h).basis i) ((AdjoinRoot.powerBasis' h).basis j) := by
  erw [PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    ← AdjoinRoot.mk_X, ← map_pow (AdjoinRoot.mk f), ← map_pow (AdjoinRoot.mk f), cyc, ← map_mul]
  simp only [gram, Matrix.of_apply, top, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
    lcoeff_apply]

theorem m2 (K : Type*) [Field K] :
    (∀ b c : K, let A := !![(0 : K), -c; 1, -b]
                let S := !![(0 : K), 1; 1, -b]
                S.IsSymm ∧ (S * A).IsSymm ∧ IsUnit S ∧ S * A = Aᵀ * S ∧
                  S * A = !![1, -b; -b, b^2 - c]) ∧
    (∀ (f : K[X]) (h : f.Monic), 1 ≤ f.natDegree →
      (gram f).IsSymm ∧ (gram f * comp h).IsSymm ∧ IsUnit (gram f) ∧
        gram f * comp h = (comp h)ᵀ * gram f) := by
  constructor
  · intro b c A S
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [S, A, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [S, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [S, A, Matrix.mul_apply, Fin.sum_univ_two]
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [S, A, Matrix.mul_apply, Fin.sum_univ_two]; ring
  intro f h _
  let B : Module.Basis (Fin f.natDegree) K (AdjoinRoot f) := (AdjoinRoot.powerBasis' h).basis
  have val (i : Fin f.natDegree) (x : AdjoinRoot f) :
      (gram f *ᵥ (B.equivFun x)) i = cyc h (B i) x := by
    conv_rhs => rw [← B.sum_repr x]
    simp only [Matrix.mulVec, dotProduct, gram_apply h, B, cyc, Finset.mul_sum, mul_smul_comm,
      map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have prod (i j : Fin f.natDegree) :
      (gram f * comp h) i j = cyc h (B i) (AdjoinRoot.root f * B j) := by
    rw [Matrix.mul_apply]
    rw [← val]
    apply Finset.sum_congr rfl
    intro k _
    erw [comp, companion, Algebra.leftMulMatrix_eq_repr_mul]
    rfl
  have hs : (gram f).IsSymm := by
    apply Matrix.ext; intro i j
    rw [Matrix.transpose_apply, gram_apply h, gram_apply h, cyc_symm]
  have hp : (gram f * comp h).IsSymm := by
    apply Matrix.ext; intro i j
    rw [Matrix.transpose_apply, prod, prod, cyc_symm h (B j), cyc_self_adjoint]
  refine ⟨hs, hp, ?_, ?_⟩
  · refine Matrix.mulVec_injective_iff_isUnit.mp ?_
    apply (injective_iff_map_eq_zero (Matrix.mulVecLin (gram f))).mpr
    intro w hw
    obtain ⟨x, rfl⟩ := B.equivFun.surjective w
    by_contra ne
    obtain ⟨y, hy⟩ := cyc_nondegenerate h x (fun e => ne (by rw [e, map_zero]))
    have h0 (i) : cyc h x (B i) = 0 := by
      rw [cyc_symm, ← val]
      exact congrFun (show gram f *ᵥ B.equivFun x = 0 from hw) i
    apply hy
    rw [← B.sum_repr y]
    unfold cyc at h0 ⊢
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, h0, smul_zero,
      Finset.sum_const_zero]
  · have he : gram f * comp h = (gram f * comp h)ᵀ := hp.symm
    rw [Matrix.transpose_mul, hs] at he
    exact he

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne1.Companion
