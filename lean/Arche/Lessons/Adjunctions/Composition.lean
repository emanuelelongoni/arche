import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w t
namespace Arche.Lessons.Adjunctions.Composition
set_option backward.isDefEq.respectTransparency false

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {G : D ⥤ C} {F' : D ⥤ E} {G' : E ⥤ D}

/-- x.cat.adjunction.composition.solution (a). Compose the two natural bijections. -/
def compose (a : F ⊣ G) (b : F' ⊣ G') : F ⋙ F' ⊣ G' ⋙ G :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y => (b.homEquiv _ _).trans (a.homEquiv X _)
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      exact (congrArg (b.homEquiv _ Y).symm
        (a.homEquiv_naturality_left_symm (Y := G'.obj Y) f g)).trans
        (b.homEquiv_naturality_left_symm _ _)
    homEquiv_naturality_right := by
      intro X Y Y' f g
      exact (congrArg (a.homEquiv X _) (b.homEquiv_naturality_right (X := F.obj X) f g)).trans
        (a.homEquiv_naturality_right _ _) }
end

abbrev U := forget₂ CommRingCat.{u} CommMonCat.{u}
abbrev V := forget CommMonCat.{u}

abbrev ringObj (M : CommMonCat.{u}) := CommRingCat.of (MonoidAlgebra ℤ M)

def rings (M : CommMonCat.{u}) (R : CommRingCat.{u}) :
    (ringObj M ⟶ R) ≃ (M ⟶ U.obj R) where
  toFun f := CommMonCat.ofHom (f.hom.toMonoidHom.comp (MonoidAlgebra.of ℤ M))
  invFun g := CommRingCat.ofHom (MonoidAlgebra.lift ℤ R M g.hom).toRingHom
  left_inv f := by
    have h := (MonoidAlgebra.lift ℤ R M).apply_symm_apply f.hom.toIntAlgHom
    exact congrArg (fun q => CommRingCat.ofHom q.toRingHom) h
  right_inv g := by
    ext x
    exact MonoidAlgebra.lift_of (R := ℤ) (A := R) g.hom x

def ringAdj := Adjunction.adjunctionOfEquivLeft (G := U) (F_obj := ringObj)
  rings (by intros; rfl)

abbrev monomials (S : Type u) := CommMonCat.of (Multiplicative (S →₀ ℕ))

def exponents (S : Type u) (M : CommMonCat.{u}) :
    (S → M) ≃ (Multiplicative (S →₀ ℕ) →* M) :=
  (Equiv.arrowCongr (Equiv.refl S) (Additive.ofMul.trans (multiplesHom (Additive M)))).trans
    (Finsupp.liftAddHom.toEquiv.trans AddMonoidHom.toMultiplicativeLeft)

def free (S : Type u) (M : CommMonCat.{u}) :
    (monomials S ⟶ M) ≃ (S ⟶ V.obj M) where
  toFun f := ↾((exponents S M).symm f.hom)
  invFun g := CommMonCat.ofHom (exponents S M g)
  left_inv f := congrArg CommMonCat.ofHom ((exponents S M).apply_symm_apply f.hom)
  right_inv g := by
    ext s
    exact congrFun ((exponents S M).symm_apply_apply g) s

def monAdj := Adjunction.adjunctionOfEquivLeft (G := V) (F_obj := monomials)
  free (by intros; rfl)

/-- x.cat.adjunction.composition.solution (b). The polynomial object is the
integer monoid ring on finitely supported natural exponents. -/
def polynomial (S : Type u) (R : CommRingCat.{u}) :
    (ringObj (monomials S) ⟶ R) ≃ (S ⟶ (U ⋙ V).obj R) :=
  (compose monAdj ringAdj).homEquiv _ _
