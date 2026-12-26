import Mathlib

open Matrix
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Corners

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

/-- Determinant on the first k coordinates, with d₀ = 1. -/
def d (A : M n) (k : ℕ) (hk : k ≤ n) : ℝ :=
  (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det

def ratios (A : M n) (i : Fin n) :=
  d A (i.val + 1) i.isLt / d A i.val i.isLt.le

abbrev cut (A : M (n+1)) : M n := A.submatrix Fin.castSucc Fin.castSucc

private lemma expand (A : M (n+1)) (z : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0) :
    A.det = A (Fin.last n) (Fin.last n) * (cut A).det := by
  rw [det_succ_row A (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · rw [pow_add, ← sq, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num [cut]
  · intro j _ hj
    cases j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j => simp [z]
  · simp

theorem certificate (A : M n) (s : A.IsSymm)
    (h : ∀ k, 0 < k → ∀ hk : k ≤ n, d A k hk ≠ 0) :
    ∃ P : M n, P.det = 1 ∧ Pᵀ * A * P = diagonal (ratios A) := by
  induction n with
  | zero =>
    refine ⟨1, det_one, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨B, db, hb⟩ := ih (cut A) (s.submatrix _) (fun k kp hk =>
      h k kp (Nat.le.step hk))
    have nz : (cut A).det ≠ 0 := by
      by_cases hn : n = 0
      · subst n
        simp
      exact h n (Nat.pos_of_ne_zero hn) (Nat.le_succ _)
    let t := Fin.last n
    let b := fun i : Fin n => A i.castSucc t
    let v := (cut A)⁻¹ *ᵥ b
    have solve : (cut A) *ᵥ v = b := by
      unfold v
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz),
        one_mulVec]
    -- Append the last vector with its projection on the old space subtracted.
    let P : M (n+1) := Matrix.of fun i j =>
      Fin.snoc (α := fun _ => ℝ)
        (Fin.snoc (α := fun _ => Fin n → ℝ) (fun k => B k) 0 i)
        (Fin.snoc (α := fun _ => ℝ) (-v) 1 i) j
    have row (j : Fin n) : P t j.castSucc = 0 := by simp [P, t]
    have pc : cut P = B := by ext; simp [P, cut]
    have detP : P.det = 1 := by rw [expand P row, pc, db]; simp [P]
    let G := Pᵀ * A * P
    have gc : cut G = Bᵀ * cut A * B := by
      ext i j
      simp [G, cut, Matrix.mul_apply, Fin.sum_univ_castSucc, P]
    have off (i : Fin n) : (A * P) i.castSucc t = 0 := by
      have e := congrFun solve i
      simp [mulVec, dotProduct, cut, b, t] at e
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc, t, P, e]
    have col (j : Fin n) : G j.castSucc t = 0 := by
      unfold G
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [off, row, show Fin.last n = t from rfl]
    have sym : Gᵀ = G := by simp [G, s.eq, Matrix.mul_assoc]
    have gr (j : Fin n) : G t j.castSucc = 0 :=
      (congrArg (fun X : M (n+1) => X j.castSucc t) sym).trans (col j)
    have last : G t t = A.det / (cut A).det := by
      apply (eq_div_iff nz).2
      have e := expand G gr
      rw [gc, det_mul, det_mul, det_transpose, db, one_mul, mul_one] at e
      rw [← show G.det = G t t * (cut A).det from e]
      simp [G, detP]
    refine ⟨P, detP, ?_⟩
    change G = _
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · rw [diagonal_apply_eq]
      exact last
    · rw [diagonal_apply_ne _ (Fin.castSucc_ne_last _).symm]
      exact gr _
    · rw [diagonal_apply_ne _ (Fin.castSucc_ne_last _)]
      exact col _
    · rename_i i j
      have e := congrArg (fun X : M n => X i j) (gc.trans hb)
      simp [cut, diagonal_apply] at e
      simpa [diagonal_apply, ratios, cut, d] using e

end Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Corners
