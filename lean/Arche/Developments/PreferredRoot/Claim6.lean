import Mathlib.Analysis.Matrix.Order

set_option autoImplicit false

namespace Arche.Developments.PreferredRoot.Claim6

open Matrix
open scoped MatrixOrder ComplexOrder

/-!
Certificate for the claim `m6` of `dev.lin.spectral.root.the-preferred-root`, stated in the problem
"A stretch and a turn". A positive matrix is Mathlib's `Matrix.PosSemidef`; `posSemidef_iff` below
says that these are the symmetric matrices without a negative eigenvalue.
-/

variable {n : ℕ}

/-- A real matrix is positive exactly if it is symmetric and has no negative eigenvalue. -/
theorem posSemidef_iff (P : Matrix (Fin n) (Fin n) ℝ) :
    P.PosSemidef ↔ Pᵀ = P ∧ ∀ (a : ℝ) (v : Fin n → ℝ), v ≠ 0 → P *ᵥ v = a • v → 0 ≤ a := by
  constructor
  · refine fun h => ⟨by simpa [IsHermitian] using h.isHermitian, fun a v hv hav => ?_⟩
    have h1 := (posSemidef_iff_dotProduct_mulVec.1 h).2 v
    rw [hav, dotProduct_smul, smul_eq_mul, star_trivial] at h1
    have h2 : 0 < v ⬝ᵥ v := by
      refine lt_of_le_of_ne ?_ fun e => hv (dotProduct_self_eq_zero.1 e.symm)
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact nonneg_of_mul_nonneg_left h1 h2
  · rintro ⟨h1, h2⟩
    have hP : P.IsHermitian := by simpa [IsHermitian] using h1
    refine hP.posSemidef_iff_eigenvalues_nonneg.2 fun i => ?_
    refine h2 _ (hP.eigenvectorBasis i).ofLp ?_ (hP.mulVec_eigenvectorBasis i)
    intro h0
    exact hP.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h0 j)

/-- Two positive matrices with the same square are equal. -/
theorem root_unique {P R : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hR : R.PosSemidef)
    (h : P * P = R * R) : P = R := by
  rw [← CFC.sqrt_unique h (nonneg_iff_posSemidef.2 hP),
    CFC.sqrt_mul_self R (nonneg_iff_posSemidef.2 hR)]

/-- If `A = Q P` with `Q` orthogonal and `P` positive, then `P` is a root of `Aᵀ A`. -/
theorem sq_eq {Q P : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (hP : P.PosSemidef) :
    P * P = (Q * P)ᵀ * (Q * P) := by
  have hs : Pᵀ = P := ((posSemidef_iff P).1 hP).1
  rw [transpose_mul, hs, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]

/-- Existence and uniqueness of the two factors. -/
theorem existsUnique_factors {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    ∃! p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      p.1ᵀ * p.1 = 1 ∧ p.2.PosSemidef ∧ A = p.1 * p.2 := by
  have hpos : (Aᵀ * A).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  set P := CFC.sqrt (Aᵀ * A) with hPdef
  have hP : P.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  have hPP : P * P = Aᵀ * A := CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.2 hpos)
  have hPu : IsUnit P := by
    have h : IsUnit (P * P) := by
      rw [hPP]
      exact ((isUnit_transpose A).2 hA).mul hA
    exact ((Commute.refl P).isUnit_mul_iff.1 h).1
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).1 hPu
  have hs : Pᵀ = P := ((posSemidef_iff P).1 hP).1
  refine ⟨(A * P⁻¹, P), ⟨?_, hP, ?_⟩, ?_⟩
  · change (A * P⁻¹)ᵀ * (A * P⁻¹) = 1
    rw [transpose_mul, transpose_nonsing_inv, hs, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, ← hPP,
      Matrix.mul_assoc P, mul_nonsing_inv P hdet, Matrix.mul_one, nonsing_inv_mul P hdet]
  · change A = A * P⁻¹ * P
    rw [Matrix.mul_assoc, nonsing_inv_mul P hdet, Matrix.mul_one]
  · rintro ⟨Q, R⟩ ⟨hQ, hR, h⟩
    change Qᵀ * Q = 1 at hQ
    change R.PosSemidef at hR
    change A = Q * R at h
    have e : R = P := root_unique hR hP (by rw [hPP, h]; exact sq_eq hQ hR)
    refine Prod.ext ?_ e
    change Q = A * P⁻¹
    rw [h, e, Matrix.mul_assoc, mul_nonsing_inv P hdet, Matrix.mul_one]

/-- The factors commute exactly if the matrix commutes with its transpose. -/
theorem commute_iff {Q P : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (hP : P.PosSemidef) :
    Q * P = P * Q ↔ (Q * P)ᵀ * (Q * P) = (Q * P) * (Q * P)ᵀ := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  have hs : Pᵀ = P := ((posSemidef_iff P).1 hP).1
  rw [← sq_eq hQ hP]
  constructor
  · intro h
    rw [h, transpose_mul, hs, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ', Matrix.one_mul]
  · intro h
    have hc : (Q * P * Qᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same Q
    have e : P = Q * P * Qᵀ := by
      refine root_unique hP hc ?_
      calc P * P = Q * P * (Q * P)ᵀ := h
        _ = Q * P * (Qᵀ * Q) * P * Qᵀ := by
          rw [transpose_mul, hs, hQ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = Q * P * Qᵀ * (Q * P * Qᵀ) := by simp only [Matrix.mul_assoc]
    calc Q * P = Q * P * (Qᵀ * Q) := by rw [hQ, Matrix.mul_one]
      _ = Q * P * Qᵀ * Q := by simp only [Matrix.mul_assoc]
      _ = P * Q := by rw [← e]

/-- The claim `m6`. -/
theorem certificate :
    -- the positive matrices are the symmetric ones without a negative eigenvalue
    (∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), P.PosSemidef ↔
      Pᵀ = P ∧ ∀ (a : ℝ) (v : Fin n → ℝ), v ≠ 0 → P *ᵥ v = a • v → 0 ≤ a) ∧
    -- an invertible matrix is `Q P` for exactly one pair
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A →
      ∃! p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
        p.1ᵀ * p.1 = 1 ∧ p.2.PosSemidef ∧ A = p.1 * p.2) ∧
    -- `P` is the one positive root of `Aᵀ A`, and the factors commute exactly if `A` commutes
    -- with its transpose
    (∀ (n : ℕ) (A Q P : Matrix (Fin n) (Fin n) ℝ), IsUnit A →
      Qᵀ * Q = 1 → P.PosSemidef → A = Q * P →
        P * P = Aᵀ * A ∧
        (∀ R : Matrix (Fin n) (Fin n) ℝ, R.PosSemidef → R * R = Aᵀ * A → R = P) ∧
        (Q * P = P * Q ↔ Aᵀ * A = A * Aᵀ)) ∧
    -- the two examples
    (∀ Q P : Matrix (Fin 2) (Fin 2) ℝ, Qᵀ * Q = 1 → P.PosSemidef →
      !![1, -2; 2, 1] = Q * P → P = √5 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ Q P : Matrix (Fin 2) (Fin 2) ℝ, Qᵀ * Q = 1 → P.PosSemidef →
      !![0, 2; 1, 0] = Q * P → P = !![1, 0; 0, 2] ∧ Q = !![0, 1; 1, 0]) := by
  refine ⟨fun n => posSemidef_iff, fun n A => existsUnique_factors, ?_, ?_, ?_⟩
  · rintro n A Q P - hQ hP rfl
    exact ⟨sq_eq hQ hP, fun R hR h => root_unique hR hP (h.trans (sq_eq hQ hP).symm),
      commute_iff hQ hP⟩
  · intro Q P hQ hP h
    refine root_unique hP (PosSemidef.one.smul (Real.sqrt_nonneg 5)) ?_
    rw [sq_eq hQ hP, ← h, smul_mul_smul_comm, Real.mul_self_sqrt (by norm_num), Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro Q P hQ hP h
    have hD : (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
      have e : (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![1, 2] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [e]
      refine PosSemidef.diagonal fun i => ?_
      fin_cases i <;> simp
    have hPe : P = !![1, 0; 0, 2] := by
      refine root_unique hP hD ?_
      rw [sq_eq hQ hP, ← h]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨hPe, ?_⟩
    rw [hPe] at h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith

end Arche.Developments.PreferredRoot.Claim6
