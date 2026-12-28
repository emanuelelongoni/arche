import Arche.Lessons.Descriptions

set_option autoImplicit false

namespace Arche.Developments.TwoWaysNotBald.Claim5

/-!
Certificate for the claim `m5` of `dev.phil.absent.denial.two-ways-not-bald`: the problem "He does not
exist". The property `G` is "exists", and every element of `M` has it.
-/

open Arche.Lessons.Descriptions

/-- The claim `m5`. -/
theorem certificate {M : Type*} (G : M → Prop) (hG : ∀ x, G x) (F : M → Prop) :
    -- the narrow denial of "the `F` is `G`" is false
    ¬ Narrow F G ∧
    -- the wide denial is true if and only if it is not so that exactly one element is `F`
    (Wide F G ↔ ¬ ExactlyOne F) :=
  ⟨fun ⟨x, _, _, h⟩ => h (hG x),
    not_congr ⟨The.exactlyOne, fun ⟨x, hx, h⟩ => ⟨x, hx, h, hG x⟩⟩⟩

end Arche.Developments.TwoWaysNotBald.Claim5
