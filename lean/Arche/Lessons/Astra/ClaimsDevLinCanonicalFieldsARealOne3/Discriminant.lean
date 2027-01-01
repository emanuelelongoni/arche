import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne3.Discriminant

open Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
abbrev Vec := Fin 2 → ℤ
def frame (A : Mat) (v : Vec) : Mat := !![v 0, (A *ᵥ v) 0; v 1, (A *ᵥ v) 1]

example : (frame !![0,-1;1,0] ![1,0]).det = 1 := by decide

lemma cancel (D x y : ℤ) (hx : x ≠ 0) (eq : D*x^2 = y^2) : IsSquare D := by
  rw [← Rat.isSquare_intCast_iff]
  refine ⟨(y:ℚ)/x,?_⟩
  have h : (x:ℚ) ≠ 0 := by exact_mod_cast hx
  rw [← sq,div_pow,eq_div_iff (by positivity)]
  exact_mod_cast eq

theorem certificate (A : Mat) :
    (∃ v : Vec, v ≠ 0 ∧ (frame A v).det = 0) ↔ IsSquare (A.trace^2 - 4*A.det) := by
  let b := A 0 1
  let c := A 1 0
  let e := A 1 1 - A 0 0
  have law (v : Vec) :
      (frame A v).det = c*(v 0)^2 + e*v 0*v 1 - b*(v 1)^2 := by
    simp [frame,det_fin_two,mulVec,dotProduct,b,c,e]; ring
  rw [show A.trace^2 - 4*A.det = e^2 + 4*b*c by
    simp [trace,Fin.sum_univ_two,det_fin_two,e,b,c]; ring]
  by_cases hb : b = 0
  · rw [hb]
    exact iff_of_true ⟨![0,1],fun h => by simpa using congrFun h 1,by simp [law,hb]⟩
      (by simpa using IsSquare.sq e)
  constructor
  · rintro ⟨v,hv,h⟩
    rw [law] at h
    have x : v 0 ≠ 0 := by
      intro z
      simp [z,hb] at h
      apply hv
      ext i
      fin_cases i <;> simp [z,h]
    apply cancel _ _ (e*v 0-2*b*v 1) x
    linear_combination 4*b*h
  · rintro ⟨z,h⟩
    refine ⟨![2*b,e+z],fun he => ?_,?_⟩
    · have := congrFun he 0
      simp [hb] at this
    · rw [law]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
      linear_combination b*h

end Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne3.Discriminant
