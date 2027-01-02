import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Tournament

open Matrix

/-- The reduction is J − I even when the signs in opposite positions are unrelated. -/
private theorem square {n : ℕ} (hn : Even n) (A : Matrix (Fin n) (Fin n) ℤ)
    (diag : ∀ i, A i i = 0) (off : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1) :
    (Int.castRingHom (ZMod 2)).mapMatrix A * (Int.castRingHom (ZMod 2)).mapMatrix A = 1 := by
  let J : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun _ _ => 1
  have shape : (Int.castRingHom (ZMod 2)).mapMatrix A = J - 1 := by
    ext i j
    change (A i j : ZMod 2) = 1 - (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j
    by_cases h : i = j
    · subst j
      simp [diag]
    · rcases off i j h with e | e <;> simp [e, h, CharTwo.neg_eq]
  have zero : J * J = 0 := by
    ext i j
    simp [J, Matrix.mul_apply, CharTwo.natCast_eq_ite, hn]
  have cancel : J + J = 0 := by
    ext i j
    exact CharTwo.add_self_eq_zero _
  rw [shape, sub_mul, mul_sub, zero, mul_one, one_mul, sub_sub_eq_add_sub]
  rw [add_comm, ← add_sub_assoc, add_zero, sub_sub, cancel, sub_zero]

/-- Odd determinant and trivial real kernel in even size, and the balanced
nonzero weights for every three-player tournament with a win and a loss per row. -/
theorem m6 :
    (∀ n : ℕ, Even n → ∀ A : Matrix (Fin n) (Fin n) ℤ, (∀ i, A i i = 0) →
      (∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1) →
      Odd A.det ∧ ∀ w : Fin n → ℝ, ((Int.castRingHom ℝ).mapMatrix A) *ᵥ w = 0 → w = 0) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℤ, (∀ i, A i i = 0) →
      (∀ i, ∃ j k, A i j = 1 ∧ A i k = -1) →
      ((Int.castRingHom ℝ).mapMatrix A) *ᵥ (fun _ => 1) = 0 ∧
      (fun _ : Fin 3 => (1 : ℝ)) ≠ 0) := by
  constructor
  · intro n hn A diag off
    have e := congrArg Matrix.det (square hn A diag off)
    rw [Matrix.det_mul, ← RingHom.map_det, Matrix.det_one] at e
    have ne : (A.det : ZMod 2) ≠ 0 := left_ne_zero_of_mul_eq_one e
    have odd : Odd A.det := by
      rw [← Int.not_even_iff_odd, even_iff_two_dvd]
      simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd A.det 2).mpr ne
    refine ⟨odd, ?_⟩
    intro w hw
    have unit : IsUnit ((Int.castRingHom ℝ).mapMatrix A) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
      have nz : A.det ≠ 0 := by intro h; simp [h] at ne
      simpa using nz
    exact Matrix.mulVec_injective_of_isUnit unit (hw.trans (Matrix.mulVec_zero _).symm)
  · intro A diag row
    refine ⟨?_, fun he => one_ne_zero (congrFun he 0)⟩
    funext i
    obtain ⟨j, k, win, loss⟩ := row i
    have ij : i ≠ j := by rintro rfl; simp [diag] at win
    have ik : i ≠ k := by rintro rfl; simp [diag] at loss
    have jk : j ≠ k := by rintro rfl; norm_num [win] at loss
    have all : Finset.univ = ({i, j, k} : Finset (Fin 3)) := by
      symm
      apply Finset.eq_univ_of_card
      simp [ij, ik, jk]
    change (∑ l : Fin 3, (A i l : ℝ) * 1) = 0
    simp [all, ij, ik, jk, diag, win, loss]

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Tournament
