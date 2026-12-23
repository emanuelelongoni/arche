import Mathlib

open Matrix Polynomial
noncomputable section
namespace Arche.Lessons.CharPoly.Triangular
variable {K : Type*} [Field K] {n : ℕ}

private def liftBlock (T : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  of (Fin.cases (Fin.cases 1 fun _ => 0) fun i => Fin.cases 0 (T i))

private lemma liftCancel (T U : Matrix (Fin n) (Fin n) K) (h : T * U = 1) :
    liftBlock T * liftBlock U = 1 := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [liftBlock, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]
  rename_i i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) j

private lemma firstColumn (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hs : A.charpoly.Splits) :
    ∃ S : (Matrix (Fin (n+1)) (Fin (n+1)) K)ˣ,
      ∀ i : Fin n, ((S⁻¹).val * A * S.val : Matrix _ _ K) i.succ 0 = 0 := by
  classical
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by rw [charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast Nat.succ_ne_zero n)
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff] at ha
  obtain ⟨v,hv,he⟩ := ha
  have eigen : A *ᵥ v = a • v := by
    rw [sub_mulVec, sub_eq_zero] at he
    simpa [scalar_apply] using he.symm
  have li : LinearIndepOn K id {v} := (linearIndepOn_singleton_iff K).mpr hv
  let I := li.extend (Set.subset_univ _)
  let b := Module.Basis.extend li
  let _ : Fintype I := FiniteDimensional.fintypeBasisIndex b
  let i : I := ⟨v, li.subset_extend (Set.subset_univ _) (Set.mem_singleton v)⟩
  let e := Fintype.equivFinOfCardEq (show Fintype.card I = n+1 by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi, Fintype.card_fin])
  let c := b.reindex (e.trans (Equiv.swap (e i) 0))
  have cv : c 0 = v := by
    change b.reindex _ 0 = _
    rw [Module.Basis.reindex_apply]
    simp only [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right, Equiv.symm_apply_apply]
    exact Module.Basis.extend_apply_self li i
  let d := Pi.basisFun K (Fin (n+1))
  let S : (Matrix (Fin (n+1)) (Fin (n+1)) K)ˣ :=
    ⟨d.toMatrix c, c.toMatrix d, d.toMatrix_mul_toMatrix_flip c, c.toMatrix_mul_toMatrix_flip d⟩
  refine ⟨S, fun j => ?_⟩
  have changeBasis : ((S⁻¹).val * A * S.val : Matrix _ _ K) = LinearMap.toMatrix c c (toLin' A) := by
    change c.toMatrix d * A * d.toMatrix c = _
    have eq : A = LinearMap.toMatrix d d (toLin' A) := by simp [d]
    conv_lhs => rw [eq]
    rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  rw [changeBasis, LinearMap.toMatrix_apply, cv, toLin'_apply, eigen, ← cv]
  simp

private lemma cpChange (P : (Matrix (Fin n) (Fin n) K)ˣ) (A : Matrix (Fin n) (Fin n) K) :
    ((P⁻¹).val * A * P.val).charpoly = A.charpoly := by
  apply charpoly_eq_of_mul_eq_mul ((isUnit_iff_isUnit_det _).mp (P⁻¹).isUnit).ne_zero
  rw [mul_assoc, P.mul_inv, mul_one]

private lemma reduce (A : Matrix (Fin n) (Fin n) K) (hs : A.charpoly.Splits) :
    ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, ((P⁻¹).val * A * P.val : Matrix _ _ K).IsUpperTriangular := by
  induction n with
  | zero => exact ⟨1, by intro i; exact Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨S,hS⟩ := firstColumn A hs
    let B := ((S⁻¹).val * A * S.val : Matrix _ _ K)
    let D := B.submatrix Fin.succ Fin.succ
    have cp : B.charpoly = A.charpoly := cpChange S A
    have factor : A.charpoly = (X - C (B 0 0)) * D.charpoly := by
      rw [← cp, charpoly, det_succ_column_zero, Finset.sum_eq_single (0 : Fin (n+1))]
      · have minor : B.charmatrix.submatrix Fin.succ Fin.succ = D.charmatrix := by
          ext i j
          simp [charmatrix_apply, D, diagonal_apply]
        simp [minor, charpoly]
      · intro i _ hi
        cases i using Fin.cases with
        | zero => contradiction
        | succ i => rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero i), show B i.succ 0 = 0 from hS i]; simp
      · simp
    obtain ⟨T,hT⟩ := ih D (hs.of_dvd A.charpoly_monic.ne_zero (factor ▸ dvd_mul_left _ _))
    let U : (Matrix (Fin (n+1)) (Fin (n+1)) K)ˣ :=
      ⟨liftBlock T.val, liftBlock (T⁻¹).val, liftCancel _ _ T.val_inv, liftCancel _ _ T.inv_val⟩
    refine ⟨S * U, ?_⟩
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc (U⁻¹).val, mul_assoc (U⁻¹).val, ← mul_assoc ((S⁻¹).val * A)]
    change (liftBlock (T⁻¹).val * (B * liftBlock T.val)).IsUpperTriangular
    intro i j hij
    change j < i at hij
    cases i using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ hij)
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, liftBlock, show ∀ i : Fin n, B i.succ 0 = 0 from hS]
      | succ j =>
        have e := hT (i := i) (j := j) (Fin.succ_lt_succ_iff.mp hij)
        rw [mul_assoc] at e
        simpa [Matrix.mul_apply, Fin.sum_univ_succ, liftBlock, D] using e

/-- lin.charpoly.triangular.proof-by-an-eigenvector -/
theorem triangular (A : Matrix (Fin n) (Fin n) K) (hs : A.charpoly.Splits) :
    ∃ P : (Matrix (Fin n) (Fin n) K)ˣ,
      let T := ((P⁻¹).val * A * P.val : Matrix _ _ K)
      T.IsUpperTriangular ∧ A.charpoly = ∏ i, (X - C (T i i)) := by
  obtain ⟨P,hP⟩ := reduce A hs
  exact ⟨P,hP,(cpChange P A).symm.trans (charpoly_of_isUpperTriangular _ hP)⟩


private lemma annihilate (T : Matrix (Fin n) (Fin n) K) (h : T.IsUpperTriangular) :
    aeval T T.charpoly = 0 := by
  let V := fun (k : ℕ) (v : Fin n → K) => ∀ i : Fin n, k ≤ i.val → v i = 0
  let d := fun k => if hk : k < n then T ⟨k,hk⟩ ⟨k,hk⟩ else 0
  have lower (k : ℕ) (v : Fin n → K) (hv : V (k+1) v) :
      V k (aeval T (X - C (d k)) *ᵥ v) := by
    intro i hi
    rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one,
      smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
    rw [mulVec, dotProduct, Finset.sum_eq_single i]
    · by_cases he : k = i.val
      · subst k
        simp [d]
      · rw [hv i (by omega), mul_zero, mul_zero]
    · intro j _ hj
      by_cases hj' : j < i
      · rw [h hj', zero_mul]
      · rw [hv j (by omega), mul_zero]
    · simp
  have kill (k : ℕ) (v : Fin n → K) (hv : V k v) :
      aeval T (∏ i ∈ Finset.range k, (X - C (d i))) *ᵥ v = 0 := by
    induction k generalizing v with
    | zero =>
      have : v = 0 := funext fun i => hv i (Nat.zero_le _)
      simp [this]
    | succ k ih =>
      rw [Finset.prod_range_succ, map_mul, ← mulVec_mulVec]
      exact ih _ (lower k v hv)
  have cp : T.charpoly = ∏ i ∈ Finset.range n, (X - C (d i)) := by
    rw [charpoly_of_isUpperTriangular T h, ← Fin.prod_univ_eq_prod_range]
    simp [d]
  rw [cp]
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec]
  exact kill n _ (by intro i hi; omega)

private lemma transport (P : (Matrix (Fin n) (Fin n) K)ˣ) (A : Matrix (Fin n) (Fin n) K)
    (p : K[X]) :
    aeval A p * P.val = P.val * aeval ((P⁻¹).val * A * P.val) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k a =>
    have pow (m : ℕ) : A^m * P.val = P.val * ((P⁻¹).val * A * P.val)^m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc P.val, ← mul_assoc P.val,
          ← mul_assoc P.val, P.mul_inv, one_mul, mul_assoc A]
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, aeval_C, map_pow, map_pow,
      aeval_X, aeval_X, mul_assoc, pow, ← mul_assoc, Algebra.commutes, mul_assoc]

/-- lin.charpoly.cayley-hamilton.proof-by-triangular-form -/
theorem byTriangular (A : Matrix (Fin n) (Fin n) K) : aeval A A.charpoly = 0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  let ψ : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) (AlgebraicClosure K) := φ.mapMatrix
  have inj : Function.Injective ψ := Matrix.map_injective φ.injective
  apply inj
  have compat : (algebraMap (AlgebraicClosure K) (Matrix (Fin n) (Fin n) (AlgebraicClosure K))).comp φ =
      ψ.comp (algebraMap K _) := by
    ext x i j
    simp [ψ, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, apply_ite φ]
  rw [map_zero, map_aeval_eq_aeval_map compat, ← charpoly_map]
  let B := A.map φ
  obtain ⟨P,hP,_⟩ := triangular B (IsAlgClosed.splits _)
  have e := transport P B B.charpoly
  have z := annihilate _ hP
  rw [cpChange] at z
  rw [z, mul_zero] at e
  change aeval B B.charpoly = 0
  rw [← mul_one (aeval B B.charpoly), ← P.mul_inv, ← mul_assoc, e, zero_mul]

/-- lin.charpoly.cayley-hamilton.proof-by-triangular-form, in dimension two. -/
theorem byTriangularTwo (A : Matrix (Fin 2) (Fin 2) K) :
    A^2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  have e := byTriangular A
  rw [charpoly_fin_two, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, aeval_C,
    ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one] at e
  exact e

end Arche.Lessons.CharPoly.Triangular
