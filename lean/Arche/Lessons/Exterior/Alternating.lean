import Mathlib
open Matrix Finset Equiv
namespace Arche.Lessons.Exterior.Alternating
variable {n m : ℕ} {R : Type*} [CommRing R]
variable (A : Matrix (Fin n) (Fin n) R) (hn : Odd n)
  (hs : ∀ i j, A j i = -A i j) (hd : ∀ i, A i i = 0)
include hn hs hd

/-- lin.exterior.odd-alternating.proof-by-pairing-permutations -/
theorem pairing : A.det = 0 := by
  classical
  rw [det_apply']
  have noFixed : ∀ σ : Perm (Fin n),
      (↑(↑(Perm.sign σ) : ℤ) : R) * (∏ i, A (σ i) i) ≠ 0 → σ⁻¹ ≠ σ := by
    intro σ ht he
    have hf : ∀ i, σ i ≠ i := by
      intro i hi
      apply ht
      rw [prod_eq_zero (mem_univ i) (by rw [hi, hd]), mul_zero]
    have hz : (∑ _i : Fin n, (1 : ZMod 2)) = 0 := by
      apply sum_involution (fun i _ => σ i)
      · intros; decide
      · exact fun i _ _ => hf i
      · simp
      · intro i _
        exact (congrArg (fun τ : Perm (Fin n) => τ (σ i)) he.symm).trans
          (σ.symm_apply_apply i)
    obtain ⟨k,hk⟩ := hn
    simp [hk, show (2 : ZMod 2) = 0 by decide] at hz
  apply sum_involution (fun σ _ => σ⁻¹)
  · intro σ _
    have h : (∏ j, A (σ⁻¹ j) j) = -(∏ i, A (σ i) i) := by
      rw [← Equiv.prod_comp σ (fun j => A (σ⁻¹ j) j)]
      simp only [show ∀ i, σ⁻¹ (σ i) = i from σ.symm_apply_apply]
      conv_lhs => arg 2; ext i; rw [hs (σ i) i]
      simp [prod_neg, hn.neg_one_pow]
    rw [h]; simp
  · exact fun σ _ => noFixed σ
  · simp
  · simp

/-- lin.exterior.odd-alternating.proof-by-the-transpose -/
theorem transposeProof : A.det = 0 := by
  let X : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
    of fun i j => if i < j then MvPolynomial.X (i,j)
      else if j < i then -MvPolynomial.X (j,i) else 0
  have skew : Xᵀ = -X := by
    ext i j
    rcases lt_trichotomy i j with h|h|h
    · simp [X,h,h.not_gt]
    · simp [X,h]
    · simp [X,h,h.not_gt]
  have zero : X.det = 0 := by
    have e := det_transpose X
    rw [skew, det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul] at e
    exact (mul_eq_zero.mp (show 2 * X.det = 0 by linear_combination -e)).resolve_left (by norm_num)
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : Fin n × Fin n => A p.1 p.2)
  have spec : f.mapMatrix X = A := by
    ext i j
    rcases lt_trichotomy i j with h|h|h
    · simp [X,f,h]
    · simp [X,f,h,hd]
    · simp [X,f,h,h.not_gt,hs i j]
  rw [← spec, ← RingHom.map_det, zero, map_zero]

omit hn hs hd in
/-- lin.exterior.false-skew-symmetric.witness -/
theorem witness :
    let M : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
    Odd 1 ∧ Mᵀ = -M ∧ M.det = 1 ∧ M.det ≠ 0 := by
  exact ⟨by decide, by decide, det_one, by simp⟩
omit hn hs hd

/-- lin.exterior.false-skew-symmetric.witness, the corrected implication. -/
theorem regularTwo (h : Odd n) (skew : Aᵀ = -A)
    (reg : ∀ a : R, 2 * a = 0 → a = 0) :
    (∀ i, A i i = 0) ∧ A.det = 0 := by
  have skewEntry (i j) : A j i = -A i j := congrArg (fun M => M i j) skew
  have diagonal (i) : A i i = 0 := by
    apply reg
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp (skewEntry i i)
  exact ⟨diagonal, pairing A h skewEntry diagonal⟩

/-- x.lin.exterior.minimum-matrix.solution -/
theorem minimumMatrix (n : ℕ) :
    let M : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((min i j).val : ℤ) + 1
    M.det = 1 ∧ ∃ N : Matrix (Fin n) (Fin n) ℤ, M * N = 1 ∧ N * M = 1 := by
  intro M
  let L : Matrix (Fin n) (Fin n) ℤ := of fun i k => if k ≤ i then 1 else 0
  have factor : M = L * Lᵀ := by
    ext i j
    have count : univ.filter (fun k => k ≤ min i j) = Iic (min i j) := by ext; simp
    rw [Matrix.mul_apply]
    calc
      M i j = ∑ k : Fin n, if k ≤ min i j then (1 : ℤ) else 0 := by
        rw [← sum_filter, count]
        simp [M, Fin.card_Iic]
      _ = _ := by
        apply sum_congr rfl
        intro k _
        simp [L, le_min_iff, ite_and]
        split_ifs <;> rfl
  have tri : L.IsLowerTriangular := by
    intro i j h
    simp [L, show ¬ j ≤ i from not_le_of_gt h]
  have unit : M.det = 1 := by
    rw [factor, det_mul, det_transpose, det_of_isLowerTriangular L tri]
    simp [L]
  exact ⟨unit, M.adjugate, by rw [mul_adjugate, unit, one_smul],
    by rw [adjugate_mul, unit, one_smul]⟩

end Arche.Lessons.Exterior.Alternating
