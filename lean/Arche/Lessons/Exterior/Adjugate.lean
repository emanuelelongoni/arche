import Mathlib

open Matrix Polynomial
namespace Arche.Lessons.Exterior.Adjugate
variable {R : Type*} [CommRing R] {n : ℕ}
local notation "I" => Fin (n+1)

private def splitFirst (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) :=
  ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm).trans (finSuccEquiv n).symm

-- Move k and j to the front, preserving the order of the surviving indices.
lemma cofactor (A : Matrix I I R) (k j : I) :
    A.adjugate j k = (-1 : R) ^ (k.val + j.val) *
      (A.submatrix k.succAbove j.succAbove).det := by
  let U := A.updateRow k (Pi.single j 1)
  let V := (U.submatrix k.cycleRange.symm id).submatrix id j.cycleRange.symm
  let L : Matrix (Fin n) Unit R := Matrix.of fun i _ => A (k.succAbove i) j
  have blocks : V.submatrix (splitFirst n) (splitFirst n) =
      fromBlocks 1 0 L (A.submatrix k.succAbove j.succAbove) := by
    ext a b
    cases a <;> cases b <;>
      simp [splitFirst, V, U, L, Fin.succAbove_ne]
  have minor := congrArg Matrix.det blocks
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, one_mul] at minor
  rw [adjugate_apply, ← minor]
  unfold V
  change U.det = _
  rw [det_permute', det_permute, pow_add]
  have sq (m : ℕ) : (-1 : R)^m * (-1)^m = 1 := by rw [← mul_pow]; simp
  simp [-Int.units_mul_self]
  grind only [sq]

private lemma expand (A : Matrix I I R) (k : I) (v : I → R) :
    (A.updateRow k v).det = ∑ j, v j * A.adjugate j k := by
  have decomp : v = ∑ j, v j • (Pi.single j 1 : I → R) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  let f : MultilinearMap (RingHom.id R) (fun _ : I => I → R) R :=
    Matrix.detRowAlternating.toMultilinearMap
  change f (Function.update A k v) = _
  conv => lhs; rw [decomp]
  refine (f.map_update_sum Finset.univ k (fun j => v j • Pi.single j 1) (fun i => A i)).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [adjugate_apply]
  exact det_updateRow_smul A k (v j) (Pi.single j 1)

private lemma right (A : Matrix I I R) : A * A.adjugate = A.det • (1 : Matrix I I R) := by
  ext i k
  rw [Matrix.mul_apply, ← expand A k (A i), Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = k
  · subst i
    simp [updateRow_eq_self]
  · rw [det_updateRow_eq_zero h, ite_eq_right h, smul_zero]

private lemma left (A : Matrix I I R) : A.adjugate * A = A.det • (1 : Matrix I I R) := by
  have h := congrArg Matrix.transpose (right Aᵀ)
  rw [transpose_mul, ← adjugate_transpose, transpose_transpose, transpose_transpose,
    transpose_smul, transpose_one, det_transpose] at h
  exact h

/-- lin.exterior.adjugate.proof, including identification with signed deleted minors. -/
theorem identities (A : Matrix I I R) (b : I → R) :
    (∀ k j, A.adjugate j k = (-1 : R) ^ (k.val + j.val) *
      (A.submatrix k.succAbove j.succAbove).det) ∧
    A * A.adjugate = A.det • (1 : Matrix I I R) ∧
    A.adjugate * A = A.det • (1 : Matrix I I R) ∧
    ∀ i, (A.adjugate *ᵥ b) i = (A.updateCol i b).det := by
  refine ⟨cofactor A, right A, left A, ?_⟩
  intro i
  let B := A.updateCol i b
  have same (j : I) : B.adjugate i j = A.adjugate i j := by
    rw [cofactor, cofactor]
    simp [B, submatrix_updateCol_succAbove]
  have h := congrArg (fun M : Matrix I I R => M i i) (left B)
  simp only [Matrix.mul_apply, same, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h
  simpa only [B, updateCol_self, mulVec, dotProduct] using h

end Arche.Lessons.Exterior.Adjugate
