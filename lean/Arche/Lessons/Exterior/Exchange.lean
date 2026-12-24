import Mathlib

open Matrix Polynomial
namespace Arche.Lessons.Exterior.Exchange
variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

private lemma clearBlocks (A : Matrix m n R) (B : Matrix n m R) :
    (1 + A * B).det = (1 + B * A).det := by
  let M := fromBlocks 1 (-A) B 1
  have lower : fromBlocks 1 0 (-B) 1 * M = fromBlocks 1 (-A) 0 (1 + B * A) := by
    simp [M, fromBlocks_multiply, add_comm]
  have upper : fromBlocks 1 A 0 1 * M = fromBlocks (1 + A * B) 0 B 1 := by
    simp [M, fromBlocks_multiply]
  have h₁ := congrArg Matrix.det lower
  have h₂ := congrArg Matrix.det upper
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one,
    one_mul, one_mul, one_mul] at h₁
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one,
    one_mul, one_mul, mul_one] at h₂
  exact h₂.symm.trans h₁

private lemma scale (A : Matrix m n R) (B : Matrix n m R) (t s : R) (h : t*s = 1) :
    t ^ Fintype.card n * (t • (1 : Matrix m m R) + A * B).det =
    t ^ Fintype.card m * (t • (1 : Matrix n n R) + B * A).det := by
  have l : t • (1 + (s • A) * B) = t • (1 : Matrix m m R) + A * B := by
    rw [smul_add, Matrix.smul_mul, smul_smul, h, one_smul]
  have r : t • (1 + B * (s • A)) = t • (1 : Matrix n n R) + B * A := by
    rw [smul_add, Matrix.mul_smul, smul_smul, h, one_smul]
  rw [← l, ← r, det_smul, det_smul, clearBlocks, mul_left_comm]

omit [DecidableEq n] in
private lemma transport {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    (A : Matrix m n R) (B : Matrix n m R) :
    f (t • (1 : Matrix m m R) + A * B).det =
      (f t • (1 : Matrix m m S) + A.map f * B.map f).det := by
  rw [RingHom.map_det, ← Matrix.map_mul (f := f)]
  congr 1
  ext i j
  change f ((t • (1 : Matrix m m R) + A * B) i j) = _
  by_cases h : i = j <;> simp [Matrix.mul_apply, h, map_sum]

/-- lin.exterior.weinstein.proof, first at one and then in Laurent polynomials. -/
theorem weinstein (A : Matrix m n R) (B : Matrix n m R) :
    (1 + A * B).det = (1 + B * A).det ∧
    (X : R[X]) ^ Fintype.card n *
      (X (R := R) • (1 : Matrix m m R[X]) + A.map C * B.map C).det =
    (X : R[X]) ^ Fintype.card m *
      (X (R := R) • (1 : Matrix n n R[X]) + B.map C * A.map C).det := by
  refine ⟨clearBlocks A B, Polynomial.toLaurent_injective ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, transport, transport, toLaurent_X]
  apply scale _ _ _ (LaurentPolynomial.T (-1))
  rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

open Finset in
private lemma high (A : Matrix n n R) (u v : n → R) (s : Finset n) (hs : 2 ≤ s.card) :
    Matrix.detRowAlternating (s.piecewise (fun i => v i • u) Aᵀ) = 0 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs
  let w := s.piecewise (fun _ => u) (fun i => Aᵀ i)
  have eq : s.piecewise (fun i => v i • u) Aᵀ =
      fun i => (if i ∈ s then v i else 1) • w i := by
    funext k
    by_cases h : k ∈ s <;> simp [w, h, Finset.piecewise]
  rw [eq, AlternatingMap.map_smul_univ, AlternatingMap.map_eq_zero_of_eq _ w
    (i := i) (j := j) (by simp [w, hi, hj]) hij, smul_zero]

/-- lin.exterior.rank-one-change.proof -/
theorem rankOne (A : Matrix n n R) (u v : n → R) :
    (A + vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  let f := (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap
  let w := fun i => v i • u
  have terms := f.map_add_eq_map_add_linearDeriv_add (fun i => Aᵀ i) w
  have vanish : (∑ s : Finset n with 2 ≤ s.card, f (s.piecewise w Aᵀ)) = 0 :=
    Finset.sum_eq_zero fun s hs => high A u v s (Finset.mem_filter.mp hs).2
  rw [vanish, add_zero, MultilinearMap.linearDeriv_apply] at terms
  have cols : (A + vecMulVec u v)ᵀ = Matrix.of ((fun i => Aᵀ i) + w) := by
    ext i j
    simp [w, vecMulVec, mul_comm]
  rw [← det_transpose, cols]
  refine terms.trans (congrArg₂ (· + ·) (det_transpose A) ?_)
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  change (Aᵀ.updateRow i (v i • u)).det = _
  rw [det_updateRow_smul, updateRow_transpose, det_transpose,
    ← cramer_eq_adjugate_mulVec, cramer_apply]

end Arche.Lessons.Exterior.Exchange
