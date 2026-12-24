import Mathlib.GroupTheory.GroupAction.Quotient
namespace Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check05
open MulAction
theorem certificate {G X : Type*} [Group G] [MulAction G X] (x : X)
    (k g : G) :
    let φ := ofQuotientStabilizer G x
    φ (k • ↑g) = φ ↑(k*g) ∧ φ ↑(k*g) = (k*g) • x ∧
    (k*g) • x = k • g • x ∧ k • g • x = k • φ ↑g :=
  ⟨rfl, ofQuotientStabilizer_mk G x _, mul_smul ..,
    congrArg (k • ·) (ofQuotientStabilizer_mk G x g).symm⟩

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check05
