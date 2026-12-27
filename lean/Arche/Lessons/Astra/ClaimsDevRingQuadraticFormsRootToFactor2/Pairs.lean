import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor2.Pairs

def answer (p a b : ℕ) : Prop :=
  p.Prime ∧ 0 < a ∧ 0 < b ∧ a^2 + 2*b^2 = p ∧
  ∀ x y : ℕ, 0 < x → 0 < y → x^2 + 2*y^2 = p → x = a ∧ y = b

lemma check (p a b : ℕ) (hp : p.Prime) (hs : p < 100)
    (h : 0 < a ∧ 0 < b ∧ a^2 + 2*b^2 = p)
    (t : ∀ x y : Fin 10, 0 < x.val → 0 < y.val →
      x.val^2 + 2*y.val^2 = p → x.val = a ∧ y.val = b) : answer p a b := by
  refine ⟨hp,h.1,h.2.1,h.2.2,?_⟩
  intro x y hx hy he
  have bx : x < 10 := by nlinarith
  have by' : y < 10 := by nlinarith
  exact t ⟨x,bx⟩ ⟨y,by'⟩ hx hy he

theorem certificate :
    answer 67 7 3 ∧ answer 73 1 6 ∧ answer 97 5 6 ∧ answer 83 9 1 ∧
    (67%8 = 3 ∧ 73%8 = 1 ∧ 97%8 = 1 ∧ 83%8 = 3) := by
  refine ⟨?_,?_,?_,?_,by decide⟩ <;> apply check <;> decide +kernel

end Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor2.Pairs
