import Arche.Developments.SixPromises.Claim2
import Arche.Developments.SixPromises.Claim3
import Arche.Developments.SixPromises.Claim4
import Arche.Developments.SixPromises.Claim5
import Arche.Developments.SixPromises.Claim6
import Arche.Developments.SixPromises.Claim7
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.TFAE

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.line.equivalent-forms.six-promises`: the six promises say
the same. The proof goes once round, and from Border to Cover and back.
-/

/-- Once round from Border to Border, and from Border to Cover and back. -/
theorem same (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    List.TFAE [Border K, Rise K, Companion K ∧ Nest K, Companion K ∧ Settle K, Select K,
      Cover K] := by
  tfae_have 1 → 2 := (Claim2.certificate K).1
  tfae_have 2 → 3 := (Claim2.certificate K).2.2
  tfae_have 3 → 5 := fun h => (Claim3.certificate K h.1 h.2).1
  tfae_have 5 → 4 := (Claim4.certificate K).1
  tfae_have 4 → 1 := fun h => Claim5.certificate K h.1 h.2
  tfae_have 1 → 6 := Claim6.certificate K
  tfae_have 6 → 1 := (Claim7.certificate K).1
  tfae_finish

/-- The claim `m8`. -/
theorem certificate :
    -- in every ordered field the six are equivalent, *Nest* and *Settle* with their companion
    (∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      List.TFAE [Border K, Rise K, Companion K ∧ Nest K, Companion K ∧ Settle K, Select K,
        Cover K]) ∧
    -- the companion is the Archimedean property
    (∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      Companion K ↔ Archimedean K) ∧
    -- the real numbers keep all six
    (Border ℝ ∧ Rise ℝ ∧ (Companion ℝ ∧ Nest ℝ) ∧ Settle ℝ ∧ Select ℝ ∧ Cover ℝ) := by
  have r : Border ℝ := fun S ne bd => Real.exists_isLUB ne bd
  have rise := (Claim2.certificate ℝ).1 r
  have nest := (Claim2.certificate ℝ).2.2 rise
  have sel := (Claim3.certificate ℝ nest.1 nest.2).1
  exact ⟨same, fun K => companion_iff K, r, rise, nest, ((Claim4.certificate ℝ).1 sel).2, sel,
    Claim6.certificate ℝ r⟩

end Arche.Developments.SixPromises.Claim8
