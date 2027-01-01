import Arche.Lessons.First.W6Modules.Plane

namespace Arche.Lessons.Astra.ClaimsDevModFirstActionWhatARingDoes1.MatrixPart

open Arche.Lessons.First.W6Modules.Action Arche.Lessons.First.W6Modules.Plane Matrix

/-- Each row gives an integer combination of x and y. Conversely, scale a
Bézout row independently for the two prescribed multiples of the gcd. -/
theorem matrixPart (x y : ℤ) (v : Col) :
    (∃ r : Mat, act (columns ℤ) r ![x,y] = v) ↔
      (↑(Int.gcd x y) : ℤ) ∣ v 0 ∧ (↑(Int.gcd x y) : ℤ) ∣ v 1 := by
  constructor
  · rintro ⟨r,rfl⟩
    have row (i : Fin 2) : (↑(Int.gcd x y) : ℤ) ∣ act (columns ℤ) r ![x,y] i := by
      rw [act_columns, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) (r i 0))
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) (r i 1))
    exact ⟨row 0,row 1⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have row (k : ℤ) :
        k * Int.gcdA x y * x + k * Int.gcdB x y * y = ↑(Int.gcd x y) * k := by
      rw [Int.gcd_eq_gcd_ab]
      ring
    refine ⟨!![a * Int.gcdA x y, a * Int.gcdB x y; b * Int.gcdA x y, b * Int.gcdB x y], ?_⟩
    rw [act_mat]
    exact (col_ext ((row a).trans ha.symm) ((row b).trans hb.symm)).trans (col_eta v)

end Arche.Lessons.Astra.ClaimsDevModFirstActionWhatARingDoes1.MatrixPart
