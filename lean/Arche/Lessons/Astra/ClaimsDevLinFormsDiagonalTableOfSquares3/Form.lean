import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares3.Form

open Module Matrix
abbrev V := Fin 2 → ℝ
noncomputable section

def q (a h c : ℝ) (v : V) := a*v 0^2 + 2*h*v 0*v 1 + c*v 1^2
def b (a h c : ℝ) (v w : V) := a*v 0*w 0 + h*(v 0*w 1 + v 1*w 0) + c*v 1*w 1
def k (v w : V) := (!![v 0,w 0;v 1,w 1] : Matrix (Fin 2) (Fin 2) ℝ).det

example : q 1 1 1 ![1,-1] = 0 := by norm_num [q]

theorem certificate (a h c : ℝ) (e f : V) (he : q a h c e ≠ 0) (hf : f ≠ 0)
    (ortho : b a h c e f = 0) :
    (∃ B : Basis (Fin 2) ℝ V, B 0 = e ∧ B 1 = f) ∧
    (∀ s t : ℝ, q a h c (s • e + t • f) = q a h c e*s^2 + q a h c f*t^2) ∧
    q a h c e * q a h c f = (a*c-h^2)*k e f^2 := by
  have li : LinearIndependent ℝ ![e,f] := by
    refine linearIndependent_fin2.mpr ⟨hf,fun t ht => he ?_⟩
    change t • f = e at ht
    calc
      q a h c e = b a h c e e := by unfold q b; ring
      _ = b a h c e (t • f) := by rw [ht]
      _ = t * b a h c e f := by simp [b]; ring
      _ = 0 := by rw [ortho,mul_zero]
  refine ⟨?_,?_,?_⟩
  · let B := basisOfLinearIndependentOfCardEqFinrank li (by simp [V])
    have u : ⇑B = ![e,f] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    exact ⟨B,by rw [u]; rfl,by rw [u]; rfl⟩
  · intro s t
    simp [q]
    unfold b at ortho
    linear_combination 2*s*t*ortho
  · have id : q a h c e * q a h c f - (a*c-h^2)*k e f^2 = b a h c e f ^ 2 := by
      simp [q,k,det_fin_two,b]
      ring
    rw [ortho] at id
    linarith

end

end Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares3.Form
