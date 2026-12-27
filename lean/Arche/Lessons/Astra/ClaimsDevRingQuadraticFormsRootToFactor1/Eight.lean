import Arche.Lessons.Next.N1Gaussian.FiveForms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor1.Eight

open Arche.Lessons.Next.N1Gaussian.FiveForms

theorem eight (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    (∃ x y : ℤ, x^2 + 2*y^2 = p) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by obtain ⟨k,hk⟩ := ho; omega
  have h := ((five_forms.1 p hp).2.1).2 h2
  push_cast at h
  exact h.trans (ZMod.exists_sq_eq_neg_two_iff h2)

end Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor1.Eight
