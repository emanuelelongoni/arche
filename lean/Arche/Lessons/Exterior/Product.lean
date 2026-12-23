import Mathlib

open Matrix Polynomial
namespace Arche.Lessons.Exterior.Product
open Equiv
variable {n : Type} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- lin.exterior.multiplicative.proof-by-uniqueness -/
theorem uniqueness (A B : Matrix n n R) : (A * B).det = A.det * B.det := by
  let f := (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).compLinearMap A.mulVecLin
  have cols (P : Matrix n n R) : f Pᵀ = (A * P).det := det_transpose (A * P)
  have basis : (⇑(Pi.basisFun R n)) = fun i => (1 : Matrix n n R)ᵀ i := by
    funext i j
    simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  have h := congrArg (fun g : (n → R) [⋀^n]→ₗ[R] R => g Bᵀ)
    (f.eq_smul_basis_det (Pi.basisFun R n))
  change f Bᵀ = f (Pi.basisFun R n) * (Pi.basisFun R n).det Bᵀ at h
  rw [basis, cols, cols, mul_one, Pi.basisFun_det] at h
  exact h.trans (congrArg (A.det * ·) (det_transpose B))

private def partialAdd (A B : Matrix n n R) (s : Finset n) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks A (Matrix.of fun i j => if j ∈ s then (A*B) i j else 0)
    (-1) (Matrix.of fun i j => if j ∈ s then 0 else B i j)

private lemma addColumns (A B : Matrix n n R) (s : Finset n) :
    (partialAdd A B s).det = (fromBlocks A 0 (-1) B).det := by
  induction s using Finset.induction_on with
  | empty =>
    congr 1
  | @insert j s hj ih =>
    let M := partialAdd A B s
    let c : n ⊕ n → R := Sum.elim (fun i => B i j) (Pi.single j 1)
    have col : partialAdd A B (insert j s) =
        M.updateCol (.inr j) (fun k => ∑ i, c i • M k i) := by
      ext k l
      cases l with
      | inl l => cases k <;> simp [M, partialAdd]
      | inr l =>
        by_cases e : l = j
        · subst l
          cases k <;> simp [partialAdd, M, c, Fintype.sum_sum_type, Pi.single_apply,
            hj, Matrix.one_apply, Matrix.mul_apply, mul_comm]
        · cases k <;> simp [M, partialAdd, e]
    rw [col, det_updateCol_sum, show c (.inr j) = 1 by simp [c], one_smul]
    exact ih

private def flipAt (s : Finset n) : n ⊕ n → n ⊕ n :=
  Sum.elim (fun i => if i ∈ s then .inr i else .inl i)
    (fun i => if i ∈ s then .inl i else .inr i)

private lemma exchange (M : Matrix (n ⊕ n) (n ⊕ n) R) (s : Finset n) :
    (M.submatrix id (flipAt s)).det = (-1 : R)^s.card * M.det := by
  induction s using Finset.induction_on with
  | empty =>
    have e : flipAt (∅ : Finset n) = id := by funext a; cases a <;> simp [flipAt]
    simp [e]
  | @insert j s hj ih =>
    have e : M.submatrix id (flipAt (insert j s)) =
        (M.submatrix id (flipAt s)).submatrix id (Equiv.swap (.inl j) (.inr j)) := by
      ext a b
      cases b with
      | inl i | inr i =>
        by_cases he : i = j
        · subst i
          simp [flipAt, hj]
        · simp [Equiv.swap_apply_def, flipAt, he]
    rw [e, det_permute', Perm.sign_swap Sum.inl_ne_inr, ih,
      Finset.card_insert_of_notMem hj, pow_succ]
    simp

/-- lin.exterior.multiplicative.proof-by-a-block-matrix -/
theorem blockProduct (A B : Matrix n n R) : (A * B).det = A.det * B.det := by
  have start := det_fromBlocks_zero₁₂ A (-1 : Matrix n n R) B
  have clear := addColumns A B Finset.univ
  have full : partialAdd A B Finset.univ = fromBlocks A (A*B) (-1) 0 := by
    ext i j
    cases i <;> cases j <;> simp [partialAdd]
  rw [full, start] at clear
  have flipped : (fromBlocks A (A*B) (-1 : Matrix n n R) 0).submatrix id
      (flipAt Finset.univ) = fromBlocks (A*B) A 0 (-1) := by
    ext i j
    cases i <;> cases j <;> simp [flipAt]
  have sign := congrArg Matrix.det flipped
  rw [exchange, clear, det_fromBlocks_zero₂₁, det_neg, det_one,
    Finset.card_univ, mul_one, mul_comm (A*B).det] at sign
  have sq : (-1 : R)^Fintype.card n * (-1)^Fintype.card n = 1 := by
    rw [← mul_pow]; simp
  have twice := congrArg ((-1 : R)^Fintype.card n * ·) sign
  simpa only [← mul_assoc, sq, one_mul] using twice.symm

private lemma elementaryField {K : Type*} [Field K] (A B : Matrix n n K) :
    (A*B).det = A.det * B.det := by
  let P := fun E : Matrix n n K => ∀ N : Matrix n n K, (E*N).det = E.det * N.det
  have factor (E : Matrix n n K) (c : K) (h : ∀ N : Matrix n n K,
      (E*N).det = c * N.det) : P E := by
    have hc : E.det = c := by simpa using h 1
    intro N
    rw [hc, h]
  have swapRows (i j : n) (hij : i ≠ j) :
      P ((1 : Matrix n n K).submatrix (Equiv.swap i j) id) := by
    apply factor _ (-1)
    intro N
    have e : (1 : Matrix n n K).submatrix (Equiv.swap i j) id * N =
        N.submatrix (Equiv.swap i j) id := by
      ext a b
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [e, det_permute, Perm.sign_swap hij]
    simp
  have stretch (d : n → K) : P (diagonal d) := by
    apply factor _ (∏ i, d i)
    intro N
    rw [← det_mul_column]
    congr 1
    ext i j
    exact diagonal_mul d N i j
  have shear (t : TransvectionStruct n K) : P t.toMatrix := by
    apply factor _ 1
    intro N
    have e : t.toMatrix * N = N.updateRow t.i (N t.i + t.c • N t.j) := by
      ext i j
      by_cases h : i = t.i
      · subst i
        simp [TransvectionStruct.toMatrix]
      · simp [TransvectionStruct.toMatrix, h, transvection_mul_apply_of_ne]
    rw [e, det_updateRow_add_smul_self _ t.hij, one_mul]
  have compose (U V : Matrix n n K) (hu : P U) (hv : P V) : P (U*V) := by
    intro N
    rw [mul_assoc, hu, hv, hu, mul_assoc]
  by_cases ha : A.det ≠ 0
  · obtain ⟨L, L', d, he⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
    have chain (l : List (TransvectionStruct n K)) :
        P (l.map TransvectionStruct.toMatrix).prod := by
      induction l with
      | nil =>
        intro N
        simp only [List.map_nil, List.prod_nil, one_mul, det_one]
      | cons t l ih => exact compose _ _ (shear t) ih
    rw [he]
    exact compose _ _ (compose _ _ (chain L) (stretch d)) (chain L') B
  · have hz : (A*B).det = 0 := by
      by_contra hb
      have u := (A*B).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hb)
      obtain ⟨C, hc⟩ := isUnit_iff_exists_inv.mp u
      have ua : IsUnit A := isUnit_iff_exists_inv.mpr ⟨B*C, by rw [← mul_assoc, hc]⟩
      exact ha (A.isUnit_iff_isUnit_det.mp ua).ne_zero
    rw [hz, not_ne_iff.mp ha, zero_mul]

private lemma transfer {S : Type*} [CommRing S] (f : R →+* S) (A B : Matrix n n R) :
    f (A*B).det = f (A.det * B.det) ↔
    (A.map f * B.map f).det = (A.map f).det * (B.map f).det := by
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.map_det, ← Matrix.map_mul (f := f)]
  rfl

/-- lin.exterior.multiplicative.proof-by-elementary-matrices, including specialization. -/
theorem elementary (A B : Matrix n n R) : (A*B).det = A.det * B.det := by
  let S := MvPolynomial ((n × n) ⊕ (n × n)) ℤ
  let U : Matrix n n S := Matrix.of fun i j => MvPolynomial.X (.inl (i,j))
  let V : Matrix n n S := Matrix.of fun i j => MvPolynomial.X (.inr (i,j))
  have poly : (U*V).det = U.det * V.det := by
    apply IsFractionRing.injective S (FractionRing S)
    exact (transfer _ U V).mpr (elementaryField _ _)
  let ev : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2))
  have a : U.map ev = A := by ext i j; exact MvPolynomial.eval₂Hom_X' _ _ _
  have b : V.map ev = B := by ext i j; exact MvPolynomial.eval₂Hom_X' _ _ _
  have h := (transfer ev U V).mp (congrArg ev poly)
  rwa [a, b] at h

end Arche.Lessons.Exterior.Product
