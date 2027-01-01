import Mathlib

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearRods

open Matrix 
noncomputable section

abbrev Vec := Fin 3 → ℝ
abbrev Table := Matrix (Fin 3) (Fin 3) ℝ
def M : Table := !![3,2,1; 2,3,1; 1,2,3]

/-- The three reversible board moves, before any choice of totals. -/
theorem board (x y z a b c : ℝ) :
    (M *ᵥ ![x,y,z] = ![a,b,c] ↔
      3*x+2*y+z = a ∧ 5*y+z = 3*b-2*a ∧ x+2*y+3*z = c) ∧
    ((3*x+2*y+z = a ∧ 5*y+z = 3*b-2*a ∧ x+2*y+3*z = c) ↔
      3*x+2*y+z = a ∧ 5*y+z = 3*b-2*a ∧ 4*y+8*z = 3*c-a) ∧
    ((3*x+2*y+z = a ∧ 5*y+z = 3*b-2*a ∧ 4*y+8*z = 3*c-a) ↔
      3*x+2*y+z = a ∧ 5*y+z = 3*b-2*a ∧ 36*z = 5*(3*c-a)-4*(3*b-2*a)) := by
  simp only [funext_iff, Fin.forall_fin_succ, M, mulVec, dotProduct, Fin.sum_univ_succ]
  simp
  grind

theorem rods (x y z : ℝ) :
    (M *ᵥ ![x,y,z] = ![39,34,26] ↔ 3*x+2*y+z = 39 ∧ 5*y+z = 24 ∧ 36*z = 99) ∧
    (M *ᵥ ![x,y,z] = ![39,34,26] ↔ x = 37/4 ∧ y = 17/4 ∧ z = 11/4) := by
  obtain ⟨h,i,j⟩ := board x y z 39 34 26
  rw [h,i,j]
  norm_num
  grind

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearRods
