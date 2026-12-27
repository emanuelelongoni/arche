import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares2.Squares

theorem product {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ x y, b x y = b y x)
    (q : V → ℝ) (hq : ∀ x, q x = b x x) (v w : V)
    (hv : q v = 5) (hw : q w = 3) (hp : q (v+w) = 12) :
    b v w = 2 ∧ q (v-w) = 4 := by
  simp only [hq,map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,symm w v] at hv hw hp ⊢
  constructor <;> linarith

theorem complete {K : Type*} [Field K] (a c : K) :
    ((∀ x y : K, 2*x^2 + 4*x*y - y^2 = a*(x+y)^2 + c*y^2) ↔ a = 2 ∧ c = -3) ∧
    (!![2,2;2,-1] : Matrix (Fin 2) (Fin 2) K).det = 2*(-3) ∧
    (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  refine ⟨⟨fun h => ?_,?_⟩,?_,?_⟩
  · have x := h 1 0
    have y := h 0 1
    simp at x y
    exact ⟨x.symm,by linear_combination x - y⟩
  · rintro ⟨rfl,rfl⟩ x y
    ring
  · simp [Matrix.det_fin_two]; ring
  · simp [Matrix.det_fin_two]
end Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares2.Squares
