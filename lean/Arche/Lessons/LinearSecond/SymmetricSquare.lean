import Arche.Lessons.Spectral.SelfAdjoint
import Arche.Lessons.LinearSecond.Flag

/-! A real matrix is similar to a symmetric one exactly if it is self-adjoint for an inner
product. -/

namespace Arche.Lessons.LinearSecond.SymmetricSquare
open Matrix Module
noncomputable section
variable {n : ℕ}

/-! ### Step 1. The criterion -/

/-- `ℝⁿ`, to be given the inner product `vᵀSw`. -/
def Space (_ : Matrix (Fin n) (Fin n) ℝ) : Type := Fin n → ℝ

variable (S : Matrix (Fin n) (Fin n) ℝ)

instance : AddCommGroup (Space S) := inferInstanceAs (AddCommGroup (Fin n → ℝ))
instance : Module ℝ (Space S) := inferInstanceAs (Module ℝ (Fin n → ℝ))
instance : FiniteDimensional ℝ (Space S) := inferInstanceAs (FiniteDimensional ℝ (Fin n → ℝ))

variable {S}

lemma swap (hs : S.IsSymm) (v w : Fin n → ℝ) : v ⬝ᵥ S *ᵥ w = w ⬝ᵥ S *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]

lemma nonneg (h : S.PosDef) (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ S *ᵥ v := by
  by_cases hv : v = 0
  · rw [hv, zero_dotProduct]
  · exact (h.dotProduct_mulVec_pos hv).le

lemma definite (h : S.PosDef) (v : Fin n → ℝ) (e : v ⬝ᵥ S *ᵥ v = 0) : v = 0 := by
  by_contra hv
  exact (h.dotProduct_mulVec_pos hv).ne' e

lemma symm_of_posDef (h : S.PosDef) : S.IsSymm := by
  simpa [IsHermitian, IsSymm] using h.isHermitian

/-- `A` is self-adjoint for `vᵀSw` if `SA` is symmetric. -/
lemma adjoint (hs : S.IsSymm) (A : Matrix (Fin n) (Fin n) ℝ) (hA : (S * A).IsSymm)
    (v w : Fin n → ℝ) : (A *ᵥ v) ⬝ᵥ S *ᵥ w = v ⬝ᵥ S *ᵥ (A *ᵥ w) := by
  rw [mulVec_mulVec, swap hA, ← mulVec_mulVec]
  exact swap hs _ _

/-- The inner product `vᵀSw` of a positive definite matrix. -/
@[instance_reducible]
def inner (h : S.PosDef) : InnerProductSpace.Core ℝ (Space S) where
  inner := fun (v w : Fin n → ℝ) => v ⬝ᵥ S *ᵥ w
  conj_inner_symm v w := swap (symm_of_posDef h) w v
  re_inner_nonneg := nonneg h
  add_left _ _ _ := add_dotProduct _ _ _
  smul_left _ _ _ := smul_dotProduct _ _ _
  definite := definite h

/-- If `S` is positive definite and `SA` symmetric, `A` is similar to a diagonal matrix. -/
theorem diagonalise (A : Matrix (Fin n) (Fin n) ℝ) (h : S.PosDef) (hA : (S * A).IsSymm) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), IsUnit P ∧ A * P = P * diagonal d := by
  let c := inner h
  let _ : NormedAddCommGroup (Space S) := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Space S) := InnerProductSpace.ofCore c.toCore
  let T : End ℝ (Space S) := A.mulVecLin
  have adj : T.IsSymmetric := adjoint (symm_of_posDef h) A hA
  obtain ⟨b, hb⟩ := Spectral.SelfAdjoint.byMaximum T adj
  choose d hd using hb
  have dim : finrank ℝ (Space S) = n := finrank_fin_fun ℝ
  let e₀ : Basis (Fin n) ℝ (Space S) := b.toBasis.reindex (finCongr dim)
  have he₀ (j) : T (e₀ j) = d ((finCongr dim).symm j) • e₀ j := by
    rw [show e₀ j = b ((finCongr dim).symm j) by
      rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis]]
    exact hd _
  let e : Basis (Fin n) ℝ (Fin n → ℝ) := e₀
  have he (j) : A *ᵥ e j = d ((finCongr dim).symm j) • e j := he₀ j
  refine ⟨(Pi.basisFun ℝ (Fin n)).toMatrix e, fun j => d ((finCongr dim).symm j), ?_, ?_⟩
  · exact ⟨⟨_, e.toMatrix (Pi.basisFun ℝ (Fin n)), Basis.toMatrix_mul_toMatrix_flip _ _,
      Basis.toMatrix_mul_toMatrix_flip _ _⟩, rfl⟩
  · ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (he j) i

/-- Part (a). -/
theorem criterion (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ P B : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ B.IsSymm ∧ A = P * B * P⁻¹) ↔
      ∃ S₁ S₂ : Matrix (Fin n) (Fin n) ℝ, S₁.PosDef ∧ S₂.IsSymm ∧ A = S₁ * S₂ := by
  constructor
  · rintro ⟨P, B, hP, hB, rfl⟩
    have hd := (Matrix.isUnit_iff_isUnit_det P).mp hP
    refine ⟨P * Pᵀ, P⁻¹ᵀ * B * P⁻¹, ?_, ?_, ?_⟩
    · simpa using Matrix.PosDef.mul_conjTranspose_self P (Matrix.vecMul_injective_of_isUnit hP)
    · simp only [IsSymm, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
    · have one : Pᵀ * P⁻¹ᵀ = 1 := by
        rw [← transpose_mul, nonsing_inv_mul _ hd, transpose_one]
      rw [Matrix.mul_assoc P Pᵀ, Matrix.mul_assoc P⁻¹ᵀ, ← Matrix.mul_assoc Pᵀ, one,
        Matrix.one_mul, Matrix.mul_assoc]
  · rintro ⟨S₁, S₂, h₁, h₂, rfl⟩
    have hd := (Matrix.isUnit_iff_isUnit_det S₁).mp h₁.isUnit
    have e : S₁⁻¹ * (S₁ * S₂) = S₂ := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul]
    obtain ⟨P, d, hP, eq⟩ := diagonalise (S₁ * S₂) h₁.inv (by rw [e]; exact h₂)
    refine ⟨P, diagonal d, hP, diagonal_transpose d, ?_⟩
    rw [← eq, Matrix.mul_assoc, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP),
      Matrix.mul_one]

/-! ### Step 2. The rotation -/

/-- The rotation by a right angle. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- A matrix `S₁S₂` with symmetric factors, the first positive definite, has a real
eigenvector if `n > 0`. -/
lemma real_eigenvector {n : ℕ} (i : Fin n) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) (h₁ : S₁.PosDef)
    (h₂ : S₂.IsSymm) : ∃ (v : Fin n → ℝ) (c : ℝ), v ≠ 0 ∧ (S₁ * S₂) *ᵥ v = c • v := by
  have hd := (Matrix.isUnit_iff_isUnit_det S₁).mp h₁.isUnit
  have e : S₁⁻¹ * (S₁ * S₂) = S₂ := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul]
  obtain ⟨P, d, hP, eq⟩ := diagonalise (S₁ * S₂) h₁.inv (by rw [e]; exact h₂)
  refine ⟨P *ᵥ Pi.single i 1, d i, ?_, ?_⟩
  · intro z
    have := Matrix.mulVec_injective_of_isUnit hP (z.trans (mulVec_zero P).symm)
    simpa using congrFun this i
  · rw [mulVec_mulVec, eq, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul,
      ← Pi.single_smul, smul_eq_mul, mul_one]

/-- x.lin.second.symmetric-square.solution. (a) A real matrix is similar to a symmetric one if
and only if it is `S₁S₂` with symmetric factors and `S₁` positive definite. (b) The rotation is
a product of two symmetric matrices, and in no such product is a factor positive definite. -/
theorem symmetricSquare :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∃ P B : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ B.IsSymm ∧ A = P * B * P⁻¹) ↔
        ∃ S₁ S₂ : Matrix (Fin n) (Fin n) ℝ, S₁.PosDef ∧ S₂.IsSymm ∧ A = S₁ * S₂) ∧
    (J = !![0, 1; 1, 0] * !![1, 0; 0, -1] ∧ (!![0, 1; 1, 0] : Matrix _ _ ℝ).IsSymm ∧
      (!![1, 0; 0, -1] : Matrix _ _ ℝ).IsSymm) ∧
    ∀ S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ, S₁.IsSymm → S₂.IsSymm → J = S₁ * S₂ →
      ¬ S₁.PosDef ∧ ¬ S₂.PosDef := by
  refine ⟨fun n => criterion, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro S₁ S₂ h₁ h₂ e
    constructor
    · intro p
      obtain ⟨v, c, v0, hv⟩ := real_eigenvector 0 S₁ S₂ p h₂
      rw [← e] at hv
      exact v0 (Flag.rotation_no_eigenvector v c hv)
    · intro p
      -- the transpose `S₂S₁` has the same eigenvalues
      obtain ⟨v, c, v0, hv⟩ := real_eigenvector 0 S₂ S₁ p h₁
      have t : S₂ * S₁ = -J := by
        rw [show S₂ * S₁ = Jᵀ by rw [e, transpose_mul, h₁.eq, h₂.eq]]
        ext i j; fin_cases i <;> fin_cases j <;> simp [J]
      rw [t, neg_mulVec] at hv
      exact v0 (Flag.rotation_no_eigenvector v (-c)
        ((neg_eq_iff_eq_neg.mp hv).trans (neg_smul c v).symm))

end
end Arche.Lessons.LinearSecond.SymmetricSquare
