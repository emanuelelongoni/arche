import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Slopes
open Filter Topology Real

def V (p r x y : ℝ) := x^2+p*x*y+r*y^2

lemma slope (p r a : ℝ) (x y : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (-x t + a*y t) t) (hy : HasDerivAt y (-y t) t) :
    HasDerivAt (fun s => V p r (x s) (y s))
      (-2*x t^2+(2*a-2*p)*x t*y t+(a*p-2*r)*y t^2) t := by
  unfold V
  convert ((hx.pow 2).add (((hx.const_mul p).mul hy))).add ((hy.pow 2).const_mul r) using 1
  ring

theorem find (p r : ℝ) :
    ((∀ x y : ℝ, -2*x^2+(4-2*p)*x*y+(2*p-2*r)*y^2 = -2*x^2-2*y^2) ↔
      p=2 ∧ r=3) ∧
    (∀ (x y : ℝ → ℝ) (t : ℝ), HasDerivAt x (-x t + 2*y t) t → HasDerivAt y (-y t) t →
      HasDerivAt (fun s => V 2 3 (x s) (y s)) (-2*x t^2-2*y t^2) t) ∧
    (∀ x y : ℝ, V 2 3 x y = (x+y)^2+2*y^2 ∧ (x ≠ 0 ∨ y ≠ 0 → 0 < V 2 3 x y)) := by
  refine ⟨⟨fun h => ?_,?_⟩,?_,?_⟩
  · constructor <;> linarith [h 0 1,h 1 1]
  · rintro ⟨rfl,rfl⟩ x y; ring
  · intro x y t hx hy
    convert slope 2 3 2 x y t hx hy using 1
    ring
  · intro x y
    unfold V
    refine ⟨by ring,?_⟩
    rintro (h|h) <;> nlinarith [sq_nonneg (x+2*y),sq_nonneg (x+y),sq_pos_of_ne_zero h]

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Slopes
