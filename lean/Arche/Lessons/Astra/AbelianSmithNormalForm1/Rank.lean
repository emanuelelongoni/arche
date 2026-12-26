import Mathlib

namespace Arche.Lessons.Astra.AbelianSmithNormalForm1.Rank
open Matrix

theorem rank {m n r : ℕ} (A D : Matrix (Fin m) (Fin n) ℤ)
    (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ)
    (hp : IsUnit P) (hq : IsUnit Q) (h : D = P * A * Q) (hr : r ≤ min m n)
    (hd : ∀ i j, D i j ≠ 0 ↔ i.val = j.val ∧ i.val < r) :
    (A.map (Int.cast : ℤ → ℚ)).rank = r := by
  let f := Int.castRingHom ℚ
  let B := D.map f
  have e : B.rank = (A.map f).rank := by
    have p : IsUnit (P.map f).det := (isUnit_iff_isUnit_det _).mp (hp.map f.mapMatrix)
    have q : IsUnit (Q.map f).det := (isUnit_iff_isUnit_det _).mp (hq.map f.mapMatrix)
    unfold B
    rw [h, Matrix.map_mul, Matrix.map_mul, rank_mul_eq_left_of_isUnit_det _ _ q,
      rank_mul_eq_right_of_isUnit_det _ _ p]
  have nz (i j) : B i j ≠ 0 ↔ i.val = j.val ∧ i.val < r := by
    simpa [B, f] using hd i j
  let w := fun j => (fun i => B i j) ⬝ᵥ (fun i => B i j)
  have diag : Bᵀ * B = diagonal w := by
    ext j k
    by_cases t : j = k
    · subst k
      rw [diagonal_apply_eq]
      rfl
    rw [diagonal_apply_ne _ t, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [transpose_apply]
    by_cases a : B i j = 0
    · rw [a,zero_mul]
    have b : B i k = 0 := by
      by_contra z
      exact t (Fin.ext (((nz i j).mp a).1.symm.trans ((nz i k).mp z).1))
    rw [b,mul_zero]
  have live (j) : w j ≠ 0 ↔ j.val < r := by
    unfold w
    rw [Ne, dotProduct_self_eq_zero]
    constructor
    · intro t
      by_contra z
      apply t
      funext i
      by_contra a
      obtain ⟨x,y⟩ := (nz i j).mp a
      omega
    · intro lt t
      exact (nz ⟨j.val,by omega⟩ j).mpr ⟨rfl,lt⟩ (congrFun t _)
  change (A.map f).rank = r
  rw [← e, ← rank_transpose_mul_self B, diag, rank_diagonal]
  let u : {j // w j ≠ 0} ≃ Fin r :=
    ⟨fun j => ⟨j.val.val,(live _).mp j.property⟩,
     fun j => ⟨⟨j.val,by omega⟩,(live _).mpr j.isLt⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr u).trans (Fintype.card_fin r)

end Arche.Lessons.Astra.AbelianSmithNormalForm1.Rank
