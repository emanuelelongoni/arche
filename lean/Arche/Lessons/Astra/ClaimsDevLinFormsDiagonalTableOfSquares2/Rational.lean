import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares2.Rational

def Occurs (a c : ℚ) : Prop :=
  ∃ α β γ δ : ℚ, Function.Bijective (fun p : ℚ × ℚ => (α*p.1 + β*p.2, γ*p.1 + δ*p.2)) ∧
    ∀ x y : ℚ, x^2 + 2*y^2 = a*(α*x+β*y)^2 + c*(γ*x+δ*y)^2

lemma invariant {a c : ℚ} (h : Occurs a c) :
    ∃ d : ℚ, a*c*d^2 = 2 := by
  obtain ⟨α,β,γ,δ,_,e⟩ := h
  have h1 : 1 = a*α^2 + c*γ^2 := by simpa using e 1 0
  have h2 : 2 = a*β^2 + c*δ^2 := by simpa using e 0 1
  have h3 : 0 = a*α*β + c*γ*δ := by linear_combination (e 1 1 - h1 - h2)/2
  refine ⟨α*δ - β*γ,?_⟩
  calc
    _ = (a*α^2+c*γ^2)*(a*β^2+c*δ^2) - (a*α*β+c*γ*δ)^2 := by ring
    _ = _ := by rw [← h1,← h2,← h3]; norm_num

theorem which_coefficients :
    ¬ Occurs 1 1 ∧ Occurs 3 6 ∧ Occurs 4 2 ∧ ¬ Occurs 2 3 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    obtain ⟨d,hd⟩ := invariant h
    have ns : ¬ IsSquare (2:ℚ) := by rw [Rat.isSquare_iff]; decide
    exact ns ⟨d,by nlinarith⟩
  · refine ⟨1/3,2/3,1/3,-1/3,?_,fun x y => by ring⟩
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun p => (p.1 + 2*p.2,p.1-p.2),?_,?_⟩ <;>
      rintro ⟨x,y⟩ <;> apply Prod.ext <;> dsimp <;> ring
  · refine ⟨1/2,0,0,1,?_,fun x y => by ring⟩
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun p => (2*p.1,p.2),?_,?_⟩ <;>
      rintro ⟨x,y⟩ <;> apply Prod.ext <;> dsimp <;> ring
  · intro h
    obtain ⟨d,hd⟩ := invariant h
    have ns : ¬ IsSquare (3:ℚ) := by rw [Rat.isSquare_iff]; decide
    exact ns ⟨3*d,by nlinarith⟩

end Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares2.Rational
