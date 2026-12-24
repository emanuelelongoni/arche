import Mathlib

open Matrix Polynomial
noncomputable section
namespace Arche.Lessons.CharPoly.Products
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
variable (A B : Matrix ι ι R)

private lemma consequences (h : (A * B).charpoly = (B * A).charpoly) :
    (A * B).trace = (B * A).trace ∧ (A * B).det = (B * A).det := by
  constructor
  · rw [trace_eq_neg_charpoly_nextCoeff, h, ← trace_eq_neg_charpoly_nextCoeff]
  · rw [det_eq_sign_charpoly_coeff, h, ← det_eq_sign_charpoly_coeff]

/-- lin.charpoly.ab-ba.proof-by-block-matrices -/
theorem byBlocks : (A * B).charpoly = (B * A).charpoly ∧
    (A * B).trace = (B * A).trace ∧ (A * B).det = (B * A).det := by
  let M := fromBlocks (scalar ι X) (A.map C) (B.map C) (1 : Matrix ι ι R[X])
  have first : M.det = (A * B).charpoly := by
    let L := fromBlocks (1 : Matrix ι ι R[X]) (-A.map C) 0 (1 : Matrix ι ι R[X])
    have e : L * M = fromBlocks (A * B).charmatrix 0 (B.map C) 1 := by
      simp [L, M, fromBlocks_multiply, charmatrix, sub_eq_add_neg]
    have := congrArg det e
    simpa [det_mul, L, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, charpoly] using this
  have second : X ^ Fintype.card ι * M.det = X ^ Fintype.card ι * (B * A).charpoly := by
    let L := fromBlocks (1 : Matrix ι ι R[X]) 0 (-B.map C) (scalar ι X)
    have e : L * M = fromBlocks (scalar ι X) (A.map C) 0 (B * A).charmatrix := by
      simp [L, M, fromBlocks_multiply, charmatrix, sub_eq_add_neg, -scalar_apply,
        scalar_comm, Commute.all, add_comm]
    have := congrArg det e
    simpa [det_mul, L, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, charpoly] using this
  rw [first] at second
  have result : (A * B).charpoly = (B * A).charpoly := by
    ext i
    simpa using congrArg (fun p : R[X] => p.coeff (i + Fintype.card ι)) second
  exact ⟨result, consequences A B result⟩

private lemma specialize {S : Type*} [CommRing S] (φ : R →+* S)
    (h : (A * B).charpoly = (B * A).charpoly) :
    (A.map φ * B.map φ).charpoly = (B.map φ * A.map φ).charpoly := by
  simpa [← charpoly_map, Matrix.map_mul] using congrArg (Polynomial.map φ) h

private def assign {S : Type*} [CommRing S] (P Q : Matrix ι ι S) :
    MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℤ →+* S :=
  MvPolynomial.eval₂Hom (Int.castRingHom S) (Sum.elim (Function.uncurry P) (Function.uncurry Q))

-- For invertible A, the two pencils are conjugate by the constant matrix A.
private lemma invertibleCase (h : IsUnit A.det) :
    (A * B).charpoly = (B * A).charpoly := by
  have intertwine := charmatrix_mul_map_C_of_mul_eq_mul (mul_assoc A B A)
  have determinants := congrArg det intertwine
  rw [det_mul, det_mul, mul_comm] at determinants
  have unit : IsUnit (A.map C).det := by
    change IsUnit (C.mapMatrix A).det
    rw [← RingHom.map_det]
    exact h.map C
  exact unit.isRegular.left determinants

/-- lin.charpoly.ab-ba.proof-by-the-generic-matrix -/
theorem byLetters : (A * B).charpoly = (B * A).charpoly ∧
    (A * B).trace = (B * A).trace ∧ (A * B).det = (B * A).det := by
  classical
  let D := MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℤ
  let U : Matrix ι ι D := of fun i j => MvPolynomial.X (.inl (i,j))
  let V : Matrix ι ι D := of fun i j => MvPolynomial.X (.inr (i,j))
  have images (P Q : Matrix ι ι R) :
      U.map (assign P Q) = P ∧ V.map (assign P Q) = Q := by
    constructor <;> ext i j <;> simp [U, V, assign, Function.uncurry]
  have hu : U.det ≠ 0 := by
    intro e
    have h := congrArg (assign (1 : Matrix ι ι ℤ) 0) e
    have idImage : U.map (assign (1 : Matrix ι ι ℤ) 0) = 1 := by
      ext i j
      simp [assign, U, Function.uncurry]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, idImage, det_one, map_zero] at h
    exact one_ne_zero h
  let φ := algebraMap D (FractionRing D)
  have inj := IsFractionRing.injective D (FractionRing D)
  have generic : (U * V).charpoly = (V * U).charpoly := by
    apply Polynomial.map_injective φ inj
    rw [← charpoly_map, ← charpoly_map, Matrix.map_mul, Matrix.map_mul]
    apply invertibleCase
    apply isUnit_iff_ne_zero.mpr
    change (φ.mapMatrix U).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff φ inj).mpr hu
  have result := specialize U V (assign A B) generic
  rw [(images A B).1, (images A B).2] at result
  exact ⟨result, consequences A B result⟩

end Arche.Lessons.CharPoly.Products
