import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace

set_option autoImplicit false

namespace Arche.Developments.SameFactor.Claim8

open Matrix Module

/-!
Certificate for the claim `m8` of `dev.lin.det.maps.same-factor`, stated in the problem
"When matrices are the vectors".
-/

variable {K : Type*} [Field K] {n : ℕ}

/-- The map `X ↦ AX`. -/
def left (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
  LinearMap.mulLeft K A

/-- The map that sends `X` to its transpose. -/
def flip (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
  (transposeLinearEquiv (Fin n) (Fin n) K K).toLinearMap

/-- The matrix of `X ↦ AX` consists of `n` blocks `A` along the diagonal. -/
theorem left_matrix (A : Matrix (Fin n) (Fin n) K) :
    LinearMap.toMatrix (stdBasis K (Fin n) (Fin n)) (stdBasis K (Fin n) (Fin n)) (left A) =
      blockDiagonal fun _ : Fin n => A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [LinearMap.toMatrix_apply, stdBasis_eq_single]
  change (A * single j l (1 : K) : Matrix (Fin n) (Fin n) K) i k = _
  rw [blockDiagonal_apply]
  by_cases h : k = l
  · subst h; simp
  · simp [h, Matrix.mul_single_apply_of_ne _ _ _ _ _ h]

theorem det_left (A : Matrix (Fin n) (Fin n) K) : LinearMap.det (left A) = A.det ^ n := by
  rw [← LinearMap.det_toMatrix (stdBasis K (Fin n) (Fin n)), left_matrix, det_blockDiagonal]
  simp

theorem trace_left (A : Matrix (Fin n) (Fin n) K) :
    LinearMap.trace K _ (left A) = n * A.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (stdBasis K (Fin n) (Fin n)), left_matrix,
    trace_blockDiagonal]
  simp

theorem flip_flip : flip K n ∘ₗ flip K n = LinearMap.id := rfl

/-- `X ↦ PXP⁻¹` in four steps: transpose, multiply by the transpose of `P⁻¹` from the left,
transpose, multiply by `P` from the left. -/
theorem det_conj (P Q : Matrix (Fin n) (Fin n) K) (h : P * Q = 1)
    (C : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K) (hC : ∀ X, C X = P * X * Q) :
    LinearMap.det C = 1 := by
  have e : C = left P ∘ₗ flip K n ∘ₗ left Qᵀ ∘ₗ flip K n := by
    refine LinearMap.ext fun X => ?_
    rw [hC]
    change _ = P * (Qᵀ * Xᵀ)ᵀ
    rw [transpose_mul, transpose_transpose, transpose_transpose, Matrix.mul_assoc]
  have h1 : LinearMap.det (flip K n) * LinearMap.det (flip K n) = 1 := by
    rw [← LinearMap.det_comp, flip_flip, LinearMap.det_id]
  have h2 : P.det * Q.det = 1 := by rw [← det_mul, h, det_one]
  rw [e, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, det_left, det_left,
    det_transpose]
  calc _ = (P.det * Q.det) ^ n * (LinearMap.det (flip K n) * LinearMap.det (flip K n)) := by ring
    _ = 1 := by rw [h1, h2, one_pow, one_mul]

/-- The transpose exchanges the places of the basis matrices. -/
theorem flip_basis (p : Fin n × Fin n) :
    flip K n (stdBasis K (Fin n) (Fin n) p) = stdBasis K (Fin n) (Fin n) p.swap := by
  obtain ⟨i, j⟩ := p
  rw [stdBasis_eq_single, Prod.swap_prod_mk, stdBasis_eq_single]
  exact transpose_single i j 1

/-- The exchange of the two entries of a pair, as a permutation of the pairs. -/
def exchange (n : ℕ) : Equiv.Perm (Fin n × Fin n) := Equiv.prodComm _ _

/-- The exchange consists of `n(n-1)/2` exchanges of two pairs. -/
theorem sign_exchange (n : ℕ) : Equiv.Perm.sign (exchange n) = (-1) ^ (n * (n - 1) / 2) := by
  have hsq : exchange n ^ 2 = 1 := by
    ext p <;> rfl
  have hs : (exchange n).supportFinset = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨i, j⟩
    simp [exchange, eq_comm]
  have hc : (exchange n).cycleType.sum = n * (n - 1) := by
    rw [Equiv.Perm.sum_cycleType, hs, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.mul_sub_one]
  have hr := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) hsq
  have hm : (exchange n).cycleType.sum = (exchange n).cycleType.card * 2 := by
    conv_lhs => rw [hr, Multiset.sum_replicate, smul_eq_mul]
  rw [Equiv.Perm.sign_of_cycleType, ← hc, hm, Nat.mul_div_cancel _ zero_lt_two, pow_add,
    Even.neg_one_pow ⟨_, mul_two _⟩, one_mul]

theorem det_flip : LinearMap.det (flip K n) = (-1) ^ (n * (n - 1) / 2) := by
  let b := stdBasis K (Fin n) (Fin n)
  have h := b.det_comp (flip K n) b
  have e : flip K n ∘ b = b ∘ exchange n := funext flip_basis
  rw [e, b.det_self, mul_one, AlternatingMap.map_perm, b.det_self, sign_exchange] at h
  rw [← h]
  simp [Units.smul_def]

theorem trace_flip : LinearMap.trace K _ (flip K n) = n := by
  rw [LinearMap.trace_eq_matrix_trace K (stdBasis K (Fin n) (Fin n)), Matrix.trace,
    Fintype.sum_prod_type]
  have h : ∀ i j : Fin n, (LinearMap.toMatrix (stdBasis K (Fin n) (Fin n))
      (stdBasis K (Fin n) (Fin n)) (flip K n)).diag (i, j) = if i = j then 1 else 0 := by
    intro i j
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, flip_basis, Basis.repr_self,
      Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
  simp

/-- The claim `m8`. In (a), (b) and (c) there is a linear map with the values that are named (and
only one, since all its values are named), and it has the determinant and the trace stated. -/
theorem certificate (K : Type*) [Field K] (n : ℕ) :
    -- (a) `X ↦ AX`
    (∀ A : Matrix (Fin n) (Fin n) K, ∃ L : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K,
      (∀ X, L X = A * X) ∧ LinearMap.det L = A.det ^ n ∧
        LinearMap.trace K _ L = n * A.trace) ∧
    -- (b) `X ↦ PXP⁻¹`
    (∀ P : Matrix (Fin n) (Fin n) K, IsUnit P →
      ∃ C : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K,
        (∀ X, C X = P * X * P⁻¹) ∧ LinearMap.det C = 1) ∧
    -- (c) the transpose
    (∃ Θ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K,
      (∀ X, Θ X = Xᵀ) ∧ LinearMap.trace K _ Θ = n ∧
        LinearMap.det Θ = (-1) ^ (n * (n - 1) / 2)) := by
  refine ⟨fun A => ⟨left A, fun _ => rfl, det_left A, trace_left A⟩, fun P hP => ?_,
    ⟨flip K n, fun _ => rfl, trace_flip, det_flip⟩⟩
  refine ⟨LinearMap.mulRight K P⁻¹ ∘ₗ LinearMap.mulLeft K P, fun _ => rfl, ?_⟩
  exact det_conj P P⁻¹ (P.mul_nonsing_inv ((isUnit_iff_isUnit_det P).1 hP)) _ fun _ => rfl

end Arche.Developments.SameFactor.Claim8
