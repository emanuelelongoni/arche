import Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Moments

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Polynomial

open Arche.Lessons.Astra.AnaPiecesComputation3.Shared Moments

/-- Expanded sum of multiples of (X^(2i)-1)(Y^(2j)-1),
where X = 2x-1, Y = 2y-1, and 1 ≤ i,j with i+j ≤ 5. -/
def trial : Terms :=
  [(540764,2,2), (-614617,0,2), (-614617,2,0), (736062,0,0), (307809,2,4),
   (-140640,0,4), (-235048,2,6), (20287,0,6), (1092,2,8), (-1092,0,8),
   (307809,4,2), (-140640,4,0), (-381930,4,4), (214761,4,6), (-235048,6,2),
   (20287,6,0), (214761,6,4), (1092,8,2), (-1092,8,0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem numeric :
    (351423 / 10000000 : ℚ) <
      2 * averageQ trial - (energyQ (dx trial) + energyQ (dy trial)) := by
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem admissible : Trial (eval trial) (eval (dx trial)) (eval (dy trial)) := by
  refine ⟨cont _, cont _, cont _, partialX _, partialY _, ?_⟩
  intro t _
  norm_num [trial, eval, z]
  constructor <;> ring

theorem lower : ∃ v dx dy : F, Trial v dx dy ∧
    0.0351423 < 2 * avg v - avg (fun x y => (dx x y)^2 + (dy x y)^2) := by
  refine ⟨_,_,_,admissible,?_⟩
  rw [energy, average, Rat.cast_add]
  have h := Rat.cast_lt (K := ℝ) |>.mpr numeric
  push_cast at h
  convert h using 1
  norm_num

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Polynomial
