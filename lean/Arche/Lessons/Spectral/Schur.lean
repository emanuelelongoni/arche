import Mathlib

noncomputable section
open Module Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Arche.Lessons.Spectral.Schur

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private lemma lastVector (T : Module.End ℂ V) [Nontrivial V] :
    ∃ u : V, ‖u‖ = 1 ∧ ∀ w ∈ (ℂ ∙ u)ᗮ, T w ∈ (ℂ ∙ u)ᗮ := by
  let A := LinearMap.adjoint T
  have hd : 0 < A.charpoly.natDegree := by rw [LinearMap.charpoly_natDegree]; exact finrank_pos
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root A.charpoly
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hd))
  obtain ⟨v,hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly A z).mpr hz).exists_hasEigenvector
  let u := (‖v‖ : ℂ)⁻¹ • v
  have he : A u = z • u := by unfold u; rw [map_smul, hv.apply_eq_smul, smul_comm]
  refine ⟨u,norm_smul_inv_norm hv.2, fun w hw => ?_⟩
  apply mem_orthogonal_singleton_iff_inner_right.mpr
  rw [← T.adjoint_inner_left, he, inner_smul_left,
    mem_orthogonal_singleton_iff_inner_right.mp hw, mul_zero]

private lemma triangular (n : ℕ) (T : Module.End ℂ V) (hn : finrank ℂ V = n) :
    ∃ b : OrthonormalBasis (Fin n) ℂ V, ∀ i j, j < i → ⟪b i,T (b j)⟫_ℂ = 0 := by
  induction n generalizing V with
  | zero =>
    exact ⟨(stdOrthonormalBasis ℂ V).reindex (finCongr hn), fun i => Fin.elim0 i⟩
  | succ n ih =>
    let : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℂ V)
    obtain ⟨u,hu,inv⟩ := lastVector T
    let W := (ℂ ∙ u)ᗮ
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    let : Fact (finrank ℂ V = n+1) := ⟨hn⟩
    have hw : finrank ℂ W = n := finrank_orthogonal_span_singleton hu0
    obtain ⟨a,ha⟩ := ih (T.restrict inv) hw
    let f : Fin (n+1) → V := Fin.snoc (α := fun _ => V) (fun i => (a i : V)) u
    have last : f (Fin.last n) = u := Fin.snoc_last _ _
    have cast (i : Fin n) : f i.castSucc = (a i : V) := Fin.snoc_castSucc _ _ _
    have ho : Orthonormal ℂ f := by
      apply orthonormal_iff_ite.mpr
      intro i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · simp [last, inner_self_eq_norm_sq_to_K, hu]
      · rename_i j
        simp [last, cast, Ne.symm (Fin.castSucc_ne_last j), mem_orthogonal_singleton_iff_inner_right.mp (a j).property]
      · rename_i i
        simp [last, cast, mem_orthogonal_singleton_iff_inner_left.mp (a i).property]
      · rename_i i j
        rw [cast, cast]
        simpa using a.inner_eq_ite i j
    have sp := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hn])
    refine ⟨OrthonormalBasis.mk ho sp.ge, ?_⟩
    rw [OrthonormalBasis.coe_mk]
    intro i j h
    cases j using Fin.lastCases
    · exact False.elim ((not_lt_of_ge (Fin.le_last i)) h)
    rename_i j
    cases i using Fin.lastCases
    · rw [last, cast]
      exact mem_orthogonal_singleton_iff_inner_right.mp (inv _ (a j).property)
    · rename_i i
      rw [cast, cast]
      exact ha i j (by simpa using h)

/-- lin.spectral.schur.proof -/
theorem schur (T : Module.End ℂ V) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V,
      ∀ i j, j < i → LinearMap.toMatrix b.toBasis b.toBasis T i j = 0 := by
  obtain ⟨b,hb⟩ := triangular _ T rfl
  refine ⟨b, ?_⟩
  simpa only [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
    b.repr_apply_apply] using hb
