import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check06

open SemidirectProduct

-- For the rejected formulas take N = H = S₃, n = 1.
abbrev S := Equiv.Perm (Fin 3)
def a : S := Equiv.swap 0 1
def b : S := Equiv.swap 1 2
def c : S := a * b

theorem certificate {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]
    (n m : N) (h k : H) :
    let φ := N.normalizerMonoidHom.comp
      (Subgroup.inclusion (show H ≤ Subgroup.normalizer (N : Set G) from
        N.normalizer_eq_top ▸ le_top))
    let p := (⟨n,h⟩ : N ⋊[φ] H) * ⟨m,k⟩
    (p.left : G) = (n : G) * (h * (m : G) * (h : G)⁻¹) ∧ p.right = h*k ∧
    (p.left : G) * p.right = (n : G) * h * m * ((h : G)⁻¹ * h) * k ∧
    (p.left : G) * p.right = ((n : G) * h) * ((m : G) * k) ∧
    c*a*c⁻¹ ≠ a ∧ c*a*c⁻¹ ≠ c*1*c⁻¹*a ∧ c*a*c⁻¹ ≠ c⁻¹*a*c ∧
    c*b ≠ b*c ∧ c*b ≠ c*a*b*a⁻¹ := by
  refine ⟨rfl,rfl,?_,?_,by decide⟩ <;>
    change (n : G) * ((h : G) * m * (h : G)⁻¹) * ((h : G) * k) = _ <;>
    simp [mul_assoc]

#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check06
