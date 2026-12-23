import Mathlib

open Matrix Polynomial
noncomputable section
namespace Arche.Lessons.LinearOde.DeterminantTriangular
-- Standalone copy of the eigenvector reduction in CharPoly/Triangular.lean.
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

open NormedSpace
open scoped Matrix.Norms.Operator
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private lemma triangularCase (A : M n) (h : A.IsUpperTriangular) :
    (exp A).det = exp A.trace := by
  have powers (k : ℕ) (i : Fin n) : (A^k) i i = (A i i)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with l|l
        · rw [h.pow k (i := i) (j := j) l, zero_mul]
        · rw [h (i := j) (j := i) l, mul_zero]
      · simp
  have entry (i j : Fin n) :
      HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (A^k) i j) (exp A i j) := by
    exact (exp_series_hasSum_exp' (𝕂 := ℂ) A).map (entryLinearMap ℂ ℂ i j)
      (entryLinearMap ℂ ℂ i j).continuous_of_finiteDimensional
  have tri : (exp A).IsUpperTriangular := by
    intro i j hij
    have e := entry i j
    simp_rw [fun k => h.pow k (i := i) (j := j) hij, smul_zero] at e
    exact e.unique hasSum_zero
  have diagExp (i : Fin n) : exp A i i = exp (A i i) := by
    have e := entry i i
    simp_rw [fun k => powers k i] at e
    exact e.unique (exp_series_hasSum_exp' (𝕂 := ℂ) _)
  rw [det_of_isUpperTriangular tri, trace, NormedSpace.exp_sum]
  exact Finset.prod_congr rfl fun i _ => diagExp i

/-- ana.ode.determinant.proof-by-triangular-form. Change to a triangular basis. -/
theorem determinant (A : M n) : (exp A).det = exp A.trace := by
  obtain ⟨P,hP⟩ := reduce A (IsAlgClosed.splits _)
  have e := triangularCase _ hP
  rw [Matrix.exp_units_conj', trace_mul_comm, ← mul_assoc, P.mul_inv, one_mul,
    det_mul, det_mul, mul_comm _ P.val.det, ← mul_assoc, ← det_mul, P.mul_inv,
    det_one, one_mul] at e
  exact e
end Arche.Lessons.LinearOde.DeterminantTriangular
