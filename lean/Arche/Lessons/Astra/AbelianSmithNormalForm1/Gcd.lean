import Mathlib

namespace Arche.Lessons.Astra.AbelianSmithNormalForm1.Gcd
open Matrix
variable {m n : ℕ}
private abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℤ

-- Repetitions contribute zero, and permuting rows preserves absolute value.
def delta (A : Mat m n) : ℕ :=
  Finset.univ.gcd (fun f : Fin n → Fin m => (A.submatrix f id).det.natAbs)

private theorem divides (A : Mat m n) (P : Mat m m) (Q : Mat n n) :
    delta A ∣ delta (P * A * Q) := by
  apply Finset.dvd_gcd
  intro f _
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,det_mul, Int.natAbs_mul]
  apply dvd_mul_of_dvd_left
  rw [← Int.natCast_dvd]
  let F := (detRowAlternating : (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ).toMultilinearMap
  let g := fun (i : Fin n) (k : Fin m) => P (f i) k • A k
  have e : (P * A).submatrix f id = Matrix.of (fun i => ∑ k, g i k) := by
    ext i j
    simp [g,Matrix.mul_apply,Finset.sum_apply]
  rw [e]
  change _ ∣ F (fun i => ∑ k, g i k)
  rw [MultilinearMap.map_sum]
  apply Finset.dvd_sum
  intro u _
  change _ ∣ F (fun i => P (f i) (u i) • A (u i))
  rw [F.map_smul_univ (fun i => P (f i) (u i)) (fun i => A (u i)), smul_eq_mul]
  apply dvd_mul_of_dvd_right
  change _ ∣ (A.submatrix u id).det
  rw [Int.natCast_dvd]
  exact Finset.gcd_dvd (Finset.mem_univ u)

theorem invariant (A : Mat m n) (P : Mat m m) (Q : Mat n n) (hp : IsUnit P) (hq : IsUnit Q) :
    delta A = delta (P * A * Q) := by
  obtain ⟨U,rfl⟩ := hp
  obtain ⟨V,rfl⟩ := hq
  apply Nat.dvd_antisymm (divides _ _ _)
  have a := divides (U.val * A * V.val) U⁻¹.val V⁻¹.val
  rw [← Matrix.mul_assoc U⁻¹.val, ← Matrix.mul_assoc U⁻¹.val, Units.inv_mul,
    Matrix.one_mul, Matrix.mul_assoc A V.val, Units.mul_inv, Matrix.mul_one] at a
  exact a

theorem diagonal (D : Mat m n) (d : Fin n → ℤ) (h : n ≤ m)
    (hd : ∀ i j, D i j = if i.val = j.val then d j else 0) :
    delta D = ∏ j, (d j).natAbs := by
  apply Nat.dvd_antisymm
  · have e : D.submatrix (Fin.castLE h) id = Matrix.diagonal d := by
      ext i j
      simp [hd,diagonal_apply,Fin.ext_iff]
      split
      · rename_i t; rw [Fin.ext t]
      · rfl
    have a : delta D ∣ (D.submatrix (Fin.castLE h) id).det.natAbs :=
      Finset.gcd_dvd (Finset.mem_univ _)
    simpa [e,det_diagonal] using a
  apply Finset.dvd_gcd
  intro f _
  let X : Mat n n := Matrix.of fun i j => if (f i).val = j.val then 1 else 0
  have e : D.submatrix f id = X * Matrix.diagonal d := by
    ext i j
    simp [hd, X, mul_diagonal,ite_mul]
  rw [e,det_mul, Int.natAbs_mul,det_diagonal,Int.natAbs_prod]
  exact dvd_mul_left _ _

end Arche.Lessons.Astra.AbelianSmithNormalForm1.Gcd
