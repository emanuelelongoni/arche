import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn2.Unique

open Matrix
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

def Turn (A U : Matrix n n ℝ) : Prop :=
  Uᵀ * U = 1 ∧ ∃ P : Matrix n n ℝ, P.PosSemidef ∧ A = U * P

omit [Fintype n] [DecidableEq n] in
private lemma symmetric {P : Matrix n n ℝ} (hp : P.PosSemidef) : Pᵀ = P := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hp.1

theorem unique_of_det (A : Matrix n n ℝ) (ha : A.det ≠ 0) : ∃! U, Turn A U := by
  have hg : (Aᵀ * A).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self A
  let P := CFC.sqrt (Aᵀ * A)
  have hp : P.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have he : P * P = Aᵀ * A := (CFC.sqrt_eq_iff _ _ hg.nonneg hp.nonneg).mp rfl
  have hd : IsUnit P.det := by
    have hm := congrArg Matrix.det he
    rw [det_mul, det_mul, det_transpose] at hm
    exact isUnit_iff_ne_zero.mpr fun hz => (mul_ne_zero ha ha) (hm.symm.trans (by rw [hz, zero_mul]))
  refine ⟨A * P⁻¹, ⟨?_, P, hp, (P.nonsing_inv_mul_cancel_right A hd).symm⟩, ?_⟩
  · rw [transpose_mul, transpose_nonsing_inv, symmetric hp, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᵀ, ← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      P.nonsing_inv_mul hd, one_mul, P.mul_nonsing_inv hd]
  · rintro U ⟨hu,Q,hq,haq⟩
    have hq' : P = Q := by
      apply (CFC.sqrt_eq_iff _ _ hg.nonneg hq.nonneg).mpr
      rw [haq, transpose_mul, symmetric hq, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
        hu, one_mul]
    rw [haq, ← hq', P.mul_nonsing_inv_cancel_right U hd]

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def swap : M := !![0,1;1,0]

lemma swap_orth : swapᵀ * swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swap, Matrix.mul_apply, Fin.sum_univ_two]

lemma two_turns (A : M) (hp : A.PosSemidef) (hs : swap * A = A) :
    Turn A 1 ∧ Turn A swap ∧ ¬ ∃! U, Turn A U := by
  have a : Turn A 1 := ⟨by simp, A, hp, (one_mul _).symm⟩
  have b : Turn A swap := ⟨swap_orth, A, hp, hs.symm⟩
  refine ⟨a, b, fun h => ?_⟩
  have he := congrArg (fun U : M => U 0 0) (h.unique a b)
  norm_num [swap] at he

theorem when_is_the_turn_determined :
    (∃! U, Turn (!![1,5;0,1] : M) U) ∧
    (¬ ∃! U, Turn (!![1,1;1,1] : M) U) ∧
    (¬ ∃! U, Turn (!![0,0;0,0] : M) U) ∧
    (∃! U, Turn (!![-1,0;0,-1] : M) U) := by
  refine ⟨unique_of_det _ (by norm_num [det_fin_two]), ?_, ?_,
    unique_of_det _ (by norm_num [det_fin_two])⟩
  · have h : (!![1,1;1,1] : M).PosSemidef := by
      let B : M := !![1,1;0,0]
      have he : (!![1,1;1,1] : M) = Bᴴ * B := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he]
      exact posSemidef_conjTranspose_mul_self _
    exact (two_turns _ h (by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [swap, Matrix.mul_apply, Fin.sum_univ_two])).2.2
  · have hz : (!![0,0;0,0] : M) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hz]
    exact (two_turns _ PosSemidef.zero (mul_zero _)).2.2

/-- Reflect a kernel direction of the positive factor. This alters the turn
while leaving its product with the stretch unchanged. -/
theorem singular (A : Matrix n n ℝ) (ha : A.det = 0) (U : Matrix n n ℝ)
    (h : Turn A U) : ∃ W, Turn A W ∧ W ≠ U := by
  obtain ⟨hu,P,hp,he⟩ := h
  obtain ⟨v,hv,hav⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ha
  have hz : v ᵥ* P = 0 := by
    have ep : P = Uᵀ * A := by rw [he, ← Matrix.mul_assoc, hu, one_mul]
    rw [← Matrix.mulVec_transpose, symmetric hp, ep, ← Matrix.mulVec_mulVec, hav, mulVec_zero]
  have hd : 0 < v ⬝ᵥ v := by simpa using dotProduct_self_star_pos_iff.mpr hv
  let c := 2 / (v ⬝ᵥ v)
  have hc : c ≠ 0 := by unfold c; positivity
  let B := c • vecMulVec v v
  have bs : Bᵀ = B := by simp [B, transpose_vecMulVec]
  have bp : B * P = 0 := by
    unfold B; rw [smul_mul_assoc, vecMulVec_mul, hz, vecMulVec_zero, smul_zero]
  have bb : B * B = B + B := by
    unfold B
    rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      smul_smul c (v ⬝ᵥ v), show c * (v ⬝ᵥ v) = 2 from div_mul_cancel₀ _ hd.ne',
      two_smul, smul_add]
  let R := 1 - B
  have hr : Rᵀ * R = 1 := by
    unfold R
    rw [transpose_sub, transpose_one, bs, sub_mul, mul_sub B, bb, one_mul, mul_one]
    abel
  refine ⟨U * R, ⟨?_,P,hp,?_⟩,?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, one_mul, hr]
  · rw [Matrix.mul_assoc, show R * P = P by simp [R,sub_mul,bp], he]
  · intro heq
    have e := congrArg (fun M => Uᵀ * M) heq
    change Uᵀ * (U * R) = Uᵀ * U at e
    rw [← Matrix.mul_assoc, hu, one_mul] at e
    have bz : B = 0 := sub_eq_self.mp e
    exact smul_ne_zero hc (vecMulVec_ne_zero hv hv) bz

end Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn2.Unique
