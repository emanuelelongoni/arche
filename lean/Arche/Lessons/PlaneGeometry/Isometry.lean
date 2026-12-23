import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.Isometry

open RealInnerProductSpace
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- geo.plane.isometry.proof. Orthogonal matrices act in the standard basis. -/
theorem classify {n : ℕ} (f : E n → E n)
    (hf : ∀ x y, ‖f x - f y‖ = ‖x-y‖) :
    (∃! p : (E n ≃ₗᵢ[ℝ] E n) × E n, ∀ x, f x = p.1 x + p.2) ∧
    Function.Bijective f := by
  let b := f 0
  let g := fun x => f x - b
  have length (x) : ‖g x‖ = ‖x‖ := by simpa [g,b] using hf x 0
  have dot (x y) : ⟪g x,g y⟫ = ⟪x,y⟫ := by
    have d : ‖g x-g y‖ = ‖x-y‖ := by simp [g,hf]
    have h := norm_sub_sq_real (g x) (g y)
    rw [d,length,length,norm_sub_sq_real] at h
    linarith
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have ortho : Orthonormal ℝ (fun i => g (e i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [dot]
    exact orthonormal_iff_ite.mp e.orthonormal i j
  have span := ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [E])
  let B := OrthonormalBasis.mk ortho span.ge
  have col (i) : B i = g (e i) := by simp [B]
  let A := e.equiv B (Equiv.refl _)
  have expansion (x) : A x = g x := by
    unfold A
    rw [OrthonormalBasis.equiv_apply]
    refine Eq.trans ?_ (B.sum_repr (g x))
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.refl_apply,OrthonormalBasis.repr_apply_apply,col,dot]
  have rep (x) : f x = A x + b := by rw [expansion]; exact (sub_add_cancel _ _).symm
  constructor
  · refine ⟨(A,b),rep,?_⟩
    rintro ⟨C,d⟩ hc
    change ∀ x, f x = C x + d at hc
    have hd : d = b := by simpa [b] using (hc 0).symm
    subst d
    refine Prod.ext ?_ rfl
    change C = A
    apply LinearIsometryEquiv.ext
    intro x
    exact add_right_cancel ((hc x).symm.trans (rep x))
  · have eq : f = (Equiv.addRight b) ∘ A := funext rep
    rw [eq]
    exact (Equiv.addRight b).bijective.comp A.bijective

/-- geo.plane.isometry.proof, in matrix coordinates. -/
theorem matrixForm {n : ℕ} (f : E n → E n)
    (hf : ∀ x y, ‖f x - f y‖ = ‖x-y‖) :
    (∃! p : Matrix (Fin n) (Fin n) ℝ × E n,
      p.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      ∀ x, f x = Matrix.toEuclideanLin p.1 x + p.2) ∧ Function.Bijective f := by
  obtain ⟨⟨⟨A,b⟩,rep,_⟩,bij⟩ := classify f hf
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let M := A.toMatrix e.toBasis e.toBasis
  have orth : M ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    A.toMatrix_mem_unitaryGroup e e
  have action : Matrix.toEuclideanLin M = A.toLinearEquiv.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (LinearMap.toMatrix e.toBasis e.toBasis).symm_apply_apply A.toLinearEquiv.toLinearMap
  have form (x) : f x = Matrix.toEuclideanLin M x + b := by
    rw [action]
    exact rep x
  refine ⟨⟨(M,b),⟨orth,form⟩,?_⟩,bij⟩
  rintro ⟨N,d⟩ ⟨_,other⟩
  change ∀ x, f x = Matrix.toEuclideanLin N x + d at other
  have eq : d = b := by simpa using (other 0).symm.trans (form 0)
  subst d
  refine Prod.ext ?_ rfl
  change N = M
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  exact add_right_cancel ((other x).symm.trans (form x))

end Arche.Lessons.PlaneGeometry.Isometry
