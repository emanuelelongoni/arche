import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessPreordersArrowsBetweenPoints1.Rename

variable {X : Type*}

/-- Different preorders obtained by renaming the points. Each relation is counted once,
even if several permutations produce it. -/
def renamings (R : X → X → Prop) : Set {S : X → X → Prop // IsPreorder X S} :=
  {S | ∃ σ : Equiv.Perm X, ∀ x y, S.val (σ x) (σ y) ↔ R x y}

local instance : MulAction (Equiv.Perm X) {S : X → X → Prop // IsPreorder X S} where
  smul σ S := ⟨fun x y => S.val (σ.symm x) (σ.symm y),
    { refl := fun _ => S.property.refl _, trans := fun _ _ _ => S.property.trans _ _ _ }⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem count [Finite X] (R : X → X → Prop) (h : IsPreorder X R) :
    Nat.card (renamings R) ∣ (Nat.card X).factorial := by
  let r : {S : X → X → Prop // IsPreorder X S} := ⟨R,h⟩
  have eq : renamings R = MulAction.orbit (Equiv.Perm X) r := by
    ext S
    constructor
    · rintro ⟨σ,e⟩
      refine ⟨σ,Subtype.ext ?_⟩
      funext x y
      change R (σ.symm x) (σ.symm y) = S.val x y
      exact propext (by simpa using (e (σ.symm x) (σ.symm y)).symm)
    · rintro ⟨σ,rfl⟩
      refine ⟨σ,fun x y => ?_⟩
      change R (σ.symm (σ x)) (σ.symm (σ y)) ↔ R x y
      simp
  rw [eq, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (Equiv.Perm X) r),
    ← Nat.card_perm]
  exact (MulAction.stabilizer (Equiv.Perm X) r).index_dvd_card

end Arche.Lessons.Astra.ClaimsDevTopNearnessPreordersArrowsBetweenPoints1.Rename
