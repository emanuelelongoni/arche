import Mathlib.Order.Defs.Unbundled

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessPreordersArrowsBetweenPoints1.Remove

variable {X : Type*}

def erasePair (R : X → X → Prop) (x y : X) (a b : X) : Prop :=
  R a b ∧ ¬ (a = x ∧ b = y)

/-- No antisymmetry is assumed. The third point must be distinct from both ends. -/
theorem criterion (R : X → X → Prop) (h : IsPreorder X R) (x y : X)
    (_hxy : R x y) (hne : x ≠ y) :
    IsPreorder X (erasePair R x y) ↔ ¬ ∃ z, z ≠ x ∧ z ≠ y ∧ R x z ∧ R z y := by
  constructor
  · rintro after ⟨z, zx, zy, xz, zyh⟩
    have a : erasePair R x y x z := ⟨xz, fun e => zy e.2⟩
    have b : erasePair R x y z y := ⟨zyh, fun e => zx e.1⟩
    exact (after.trans x z y a b).2 ⟨rfl, rfl⟩
  · intro no
    refine { refl := fun z => ⟨h.refl z, fun e => hne (e.1.symm.trans e.2)⟩
             trans := ?_ }
    rintro a b c ⟨ab, first⟩ ⟨bc, second⟩
    refine ⟨h.trans a b c ab bc, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact no ⟨b, fun e => second ⟨e, rfl⟩, fun e => first ⟨rfl, e⟩, ab, bc⟩

end Arche.Lessons.Astra.ClaimsDevTopNearnessPreordersArrowsBetweenPoints1.Remove
