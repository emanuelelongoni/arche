import Arche.Lessons.Astra.LevelsAboveTreatises.LinearRods

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearBox

open Matrix LinearRods 
noncomputable section

def box (a b c : Vec) : ℝ := Matrix.det ((Matrix.of ![a,b,c] : Table)ᵀ)

theorem cramer (a b c : Vec) (x y z : ℝ) (h : box a b c ≠ 0) :
    let t := x • a + y • b + z • c
    x = box t b c / box a b c ∧ y = box a t c / box a b c ∧ z = box a b t / box a b c := by
  dsimp only
  refine ⟨(eq_div_iff h).mpr ?_, (eq_div_iff h).mpr ?_, (eq_div_iff h).mpr ?_⟩ <;>
    simp only [box, det_transpose] <;> simp [det_fin_three] <;> ring

def change (s : ℝ) : Table := !![3,2,1; 2,3,1; 1,2,s]

theorem volumes : M.det = 27+2+4-12-6-3 ∧ M.det = 12 ∧ ∀ s, (change s).det = 5*s-3 := by
  norm_num [M, change, det_fin_three]
  intro s
  ring

/-- At the flat value, every point of the plane has a preimage with
any prescribed last coordinate. -/
theorem plane (u v w : ℝ) :
    ((∃ p : Vec, change (3/5) *ᵥ p = ![u,v,w]) ↔ u-4*v+5*w = 0) ∧
    (u-4*v+5*w = 0 → ∀ z : ℝ,
      change (3/5) *ᵥ ![(3*u-2*v-z)/5,(3*v-2*u-z)/5,z] = ![u,v,w]) := by
  have all : u-4*v+5*w = 0 → ∀ z : ℝ,
      change (3/5) *ᵥ ![(3*u-2*v-z)/5,(3*v-2*u-z)/5,z] = ![u,v,w] := by
    intro h z
    ext i
    fin_cases i <;> simp [change,mulVec,dotProduct,Fin.sum_univ_succ] <;> linarith
  refine ⟨⟨?_, fun h => ⟨_, all h 0⟩⟩, all⟩
  rintro ⟨p,h⟩
  simp [funext_iff, Fin.forall_fin_succ, change, dotProduct, Fin.sum_univ_succ] at h
  linarith

theorem first (x y z : ℝ) :
    x = box (M *ᵥ ![x,y,z]) ![2,3,2] ![1,1,3] / 12 := by
  apply (eq_div_iff (by norm_num : (12:ℝ) ≠ 0)).mpr
  simp only [box, det_transpose]
  simp [M, det_fin_three, dotProduct, Fin.sum_univ_succ]
  ring

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearBox
