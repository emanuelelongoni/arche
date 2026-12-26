import Arche.Lessons.Sheaves.Cech

/-! Auxiliary for `Heights`, `Angles`, `Signs` and `AnyCover`: homomorphisms out of `Ȟ¹` that are given
on cocycles, and the cocycles that a morphism of sheaves produces. -/

namespace Arche.Lessons.LocalChoices.SharedClasses
open TopologicalSpace Sheaves

variable {X : Type} [TopologicalSpace X] {m : ℕ} {F G : Presheaf X} {U : Fin m → Opens X}
  {K : Type} [AddCommGroup K]

/-- A surjective homomorphism on cocycles that is `0` exactly on the coboundaries gives an
isomorphism on `Ȟ¹`. -/
noncomputable def equivOf (φ : Z1 F U →+ K) (surj : Function.Surjective φ)
    (ker : ∀ f, cls F U f = 0 ↔ φ f = 0) : H F U 1 ≃+ K :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (cls_surjective F U)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun f => ker f)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ surj))

lemma equivOf_cls (φ : Z1 F U →+ K) (surj : Function.Surjective φ)
    (ker : ∀ f, cls F U f = 0 ↔ φ f = 0) (f : Z1 F U) : equivOf φ surj ker (cls F U f) = φ f := by
  have : (QuotientAddGroup.quotientKerEquivOfSurjective _ (cls_surjective F U)).symm
      (cls F U f) = QuotientAddGroup.mk f := (AddEquiv.symm_apply_eq _).2 rfl
  simp only [equivOf, AddEquiv.trans_apply, this]
  rfl

/-- A morphism of sheaves carries cocycles to cocycles. -/
def mapZ (φ : Hom F G) (U : Fin m → Opens X) : Z1 F U →+ Z1 G U where
  toFun f := ⟨fun i j => φ.app _ (f.1 i j), fun i j k => by
    rw [← φ.naturality, ← φ.naturality, ← φ.naturality, ← map_add, f.2 i j k]⟩
  map_zero' := Subtype.ext (funext fun i => funext fun j => map_zero (φ.app (U i ⊓ U j)))
  map_add' f g := Subtype.ext (funext fun i => funext fun j =>
    map_add (φ.app (U i ⊓ U j)) (f.1 i j) (g.1 i j))

@[simp] lemma mapZ_apply (φ : Hom F G) (f : Z1 F U) (i j : Fin m) :
    (mapZ φ U f).1 i j = φ.app _ (f.1 i j) := rfl

end Arche.Lessons.LocalChoices.SharedClasses
