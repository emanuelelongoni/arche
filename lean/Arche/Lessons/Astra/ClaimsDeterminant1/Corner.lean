import Mathlib
namespace Arche.Lessons.Astra.ClaimsDeterminant1.Corner
open Matrix

noncomputable section
abbrev Pt := Fin 3 → ℝ

/-- Half the Euclidean length of the cross product of the two sides. -/
def area (p q r : Pt) : ℝ :=
  let v := crossProduct (q-p) (r-p)
  Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / 2

lemma square (p q r : Pt) :
    let v := crossProduct (q-p) (r-p)
    area p q r ^ 2 = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / 4 := by
  unfold area
  dsimp only
  rw [div_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem certificate (a b c : ℝ) :
    let X : Pt := ![a,0,0]
    let Y : Pt := ![0,b,0]
    let Z : Pt := ![0,0,c]
    area X Y Z ^ 2 = area 0 X Y ^ 2 + area 0 Y Z ^ 2 + area 0 Z X ^ 2 := by
  simp [square,crossProduct]
  ring

end
end Arche.Lessons.Astra.ClaimsDeterminant1.Corner
