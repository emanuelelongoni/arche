import Arche.Lessons.Next.N1Factoring.Count

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Fixed

open Arche.Lessons.Next.N1Factoring.Count

/-- The two fixed spaces in reading order. Count names the quintics by the
exponent of the middle term, and h₁ is X⁴ + X³ + X. -/
theorem m3 :
    (∀ a : AdjoinRoot f₂, a ^ 2 = a ↔ a = 0 ∨ a = 1) ∧
    (∀ a : AdjoinRoot f₁, a ^ 2 = a ↔
      ∃ c d : ZMod 2, a = c • 1 + d • AdjoinRoot.mk f₁ h₁) ∧
    LinearIndependent (ZMod 2) ![1, AdjoinRoot.mk f₁ h₁] := by
  refine ⟨fun a => ?_, fun a => ?_, independent₁⟩
  · simpa only [mem_fixed, ZMod.card] using fixed₂ a
  · simpa only [mem_fixed, ZMod.card] using fixed₁ a

end Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Fixed
