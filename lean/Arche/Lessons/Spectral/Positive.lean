import Mathlib

open Module Module.End LinearMap Polynomial ComplexConjugate
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace Arche.Lessons.Spectral.Positive

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [FiniteDimensional K E]

variable {T : End K E}

-- In Mathlib the second slot is linear.
omit [FiniteDimensional K E] in
private theorem formToSpectrum (h : ∀ x, 0 ≤ inner K x (T x)) :
    ∀ a, HasEigenvalue T a → 0 ≤ a := by
  intro a ha
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  let y := ((‖x‖ : K)⁻¹ : K) • x
  have hn : ‖y‖ = 1 := by simp [y, norm_smul, hx.2]
  have hy : T y = a • y := by
    simp only [y, map_smul, hx.apply_eq_smul, smul_comm a]
  simpa [hy, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] using h y

private theorem diagonalAdjoint {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι K E)
    (r : ι → ℝ) (S : End K E) (hs : ∀ i, S (b i) = (r i : K) • b i) :
    adjoint S = S := by
  classical
  apply b.toBasis.ext
  intro i
  apply b.repr.injective
  ext j
  simp only [b.coe_toBasis, OrthonormalBasis.repr_apply_apply, adjoint_inner_right,
    hs, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  by_cases e : j = i
  · subst j; rfl
  · simp [b.orthonormal.2 e]

private theorem factor (ht : T.IsSymmetric) (h : ∀ a, HasEigenvalue T a → 0 ≤ a) :
    ∃ S : End K E, T = adjoint S * S := by
  let b := ht.eigenvectorBasis rfl
  let r := ht.eigenvalues rfl
  have hr (i) : 0 ≤ r i := RCLike.ofReal_nonneg.mp (h _ (ht.hasEigenvalue_eigenvalues rfl i))
  let S := b.toBasis.constr K (fun i => (Real.sqrt (r i) : K) • b i)
  have hs (i) : S (b i) = (Real.sqrt (r i) : K) • b i := by
    unfold S
    rw [← b.coe_toBasis, Basis.constr_basis, b.coe_toBasis]
  refine ⟨S, ?_⟩
  rw [diagonalAdjoint b _ S hs]
  apply b.toBasis.ext
  intro i
  simp only [b.coe_toBasis, mul_apply_eq_comp, hs, map_smul, smul_smul,
    ← RCLike.ofReal_mul, Real.mul_self_sqrt (hr i)]
  exact ht.apply_eigenvectorBasis rfl i

/-- lin.spectral.positive.proof. The three implications in cyclic order. -/
theorem positive (ht : T.IsSymmetric) :
    List.TFAE [∀ x, 0 ≤ inner K x (T x), ∀ a, HasEigenvalue T a → 0 ≤ a,
      ∃ S : End K E, T = adjoint S * S] := by
  tfae_have 1 → 2 := formToSpectrum
  tfae_have 2 → 3 := factor ht
  tfae_have 3 → 1 := by
    rintro ⟨S, rfl⟩ x
    rw [mul_apply_eq_comp, adjoint_inner_right]
    simp [inner_self_eq_norm_sq_to_K]
  tfae_finish

open Matrix

/-- lin.spectral.false-product-positive.witness. The two forms and the asymmetric product. -/
theorem witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,1]
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]
    S.PosSemidef ∧ T.PosSemidef ∧ S*T = !![2,0;1,0] ∧ ¬ (S*T).PosSemidef := by
  intro S T
  have hs : S.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · unfold IsHermitian
      ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    · simp [dotProduct, mulVec, Fin.sum_univ_two, S]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
  have ht : T.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · unfold IsHermitian
      ext i j; fin_cases i <;> fin_cases j <;> simp [T]
    · simpa [dotProduct, mulVec, Fin.sum_univ_two, T] using mul_self_nonneg (v 0)
  have he : S*T = !![2,0;1,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S,T, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hs,ht,he,fun h => ?_⟩
  rw [he] at h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h.1
  norm_num at h01

end Arche.Lessons.Spectral.Positive
