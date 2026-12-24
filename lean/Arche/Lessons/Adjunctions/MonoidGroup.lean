import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w t
namespace Arche.Lessons.Adjunctions.MonoidGroup
set_option backward.isDefEq.respectTransparency false
abbrev I := forget₂ GrpCat.{u} MonCat.{u}
abbrev unitsObj (M : MonCat.{u}) := GrpCat.of Mˣ

def liftUnits {H : Type u} [Group H] {M : Type u} [Monoid M] (f : H →* M) : H →* Mˣ :=
  Units.liftRight f (fun x => ⟨f x, f x⁻¹, by rw [← map_mul]; simp,
    by rw [← map_mul]; simp⟩) (fun _ => rfl)

def unitsEquiv (H : GrpCat.{u}) (M : MonCat.{u}) :
    (I.obj H ⟶ M) ≃ (H ⟶ unitsObj M) where
  toFun f := GrpCat.ofHom (liftUnits (H := H) f.hom)
  invFun g := MonCat.ofHom ((Units.coeHom M : Mˣ →* M).comp g.hom)
  left_inv f := by ext; rfl
  right_inv g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Units.ext
    rfl

def rightAdj := Adjunction.adjunctionOfEquivRight (F := I) (G_obj := unitsObj)
  unitsEquiv (by intros; apply ConcreteCategory.hom_ext; intro x; apply Units.ext; rfl)

variable (M : Type u) [Monoid M]
def relations : Set (FreeGroup M) :=
  {r | r = FreeGroup.of (1 : M) ∨ ∃ x y : M,
    r = (FreeGroup.of x * FreeGroup.of y) * (FreeGroup.of (x*y))⁻¹}

abbrev GP := PresentedGroup (relations M)

def gen : M →* GP M where
  toFun := PresentedGroup.of
  map_one' := PresentedGroup.one_of_mem (rels := relations M)
    (x := FreeGroup.of 1) (Or.inl rfl)
  map_mul' x y := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relations M)
      (x := FreeGroup.of x * FreeGroup.of y) (y := FreeGroup.of (x*y)) (Or.inr ⟨x,y,rfl⟩)
    rw [map_mul] at h
    exact h.symm

def liftGP {H : Type*} [Group H] (f : M →* H) : GP M →* H :=
  PresentedGroup.toGroup (f := fun x => f x) (by
    rintro r (rfl | ⟨x,y,rfl⟩) <;> simp)

@[simp] lemma lift_gen {H : Type*} [Group H] (f : M →* H) (x : M) :
    liftGP M f (gen M x) = f x := PresentedGroup.toGroup.of _

abbrev groupObj (N : MonCat.{u}) := GrpCat.of (GP N)

def groupEquiv (N : MonCat.{u}) (H : GrpCat.{u}) :
    (groupObj N ⟶ H) ≃ (N ⟶ I.obj H) where
  toFun g := MonCat.ofHom (g.hom.comp (gen N))
  invFun f := GrpCat.ofHom (liftGP N (H := H) f.hom)
  left_inv g := by
    apply GrpCat.hom_ext
    apply PresentedGroup.ext
    intro x
    exact lift_gen N (g.hom.comp (gen N)) x
  right_inv f := by
    ext x
    exact lift_gen N (H := H) f.hom x

def leftAdj := Adjunction.adjunctionOfEquivLeft (G := I) (F_obj := groupObj)
  groupEquiv (by intros; rfl)

abbrev N := Multiplicative ℕ
abbrev Z := Multiplicative ℤ
abbrev two := WithZero Unit

lemma natUnits (x : Nˣ) : x = 1 := by
  apply Units.ext
  have h := congrArg Multiplicative.toAdd x.val_inv
  change x.val.toAdd + x.inv.toAdd = 0 at h
  exact Multiplicative.toAdd.injective (Nat.eq_zero_of_add_eq_zero_right h)

def integers : GP N ≃* Z := by
  let f : N →* Z := powersHom Z (Multiplicative.ofAdd 1)
  let g : Z →* GP N := zpowersHom _ (gen N (Multiplicative.ofAdd 1))
  refine MonoidHom.toMulEquiv (liftGP N f) g ?_ ?_
  · apply PresentedGroup.ext
    intro x
    have h : g.comp f = gen N := by
      apply (powersHom _).symm.injective
      change g (f (Multiplicative.ofAdd 1)) = _
      simp [g, f, powersHom, zpowersHom, multiplesHom]
    change g (liftGP N f (gen N x)) = gen N x
    rw [lift_gen]
    exact DFunLike.congr_fun h x
  · apply (zpowersHom _).symm.injective
    change liftGP N f (g (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1
    simp [g, f, powersHom, zpowersHom, multiplesHom]

lemma twoCases (x : two) : x = 0 ∨ x = 1 := by
  exact WithZero.cases_on x (.inl rfl) (fun a => by cases a; exact .inr rfl)

lemma twoUnits (x : twoˣ) : x = 1 := by
  exact Units.ext ((twoCases x.val).resolve_left x.ne_zero)

lemma twoGroup : Subsingleton (GP two) := by
  have h0 : gen two 0 = 1 := by
    apply mul_left_cancel (a := gen two 0)
    rw [← map_mul, zero_mul, mul_one]
  have h : MonoidHom.id (GP two) = 1 := by
    apply PresentedGroup.ext
    intro x
    change gen two x = 1
    rcases twoCases x with rfl | rfl
    · exact h0
    · exact map_one _
  exact ⟨fun x y => (show x = 1 from DFunLike.congr_fun h x).trans
    (show y = 1 from DFunLike.congr_fun h y).symm⟩

/-- x.cat.adjunction.monoid-group.solution. Both adjunctions and both evaluations. -/
theorem solution :
    (∃ (R : MonCat.{u} ⥤ GrpCat.{u}) (L : MonCat.{u} ⥤ GrpCat.{u}),
      Nonempty (I ⊣ R) ∧ Nonempty (L ⊣ I) ∧ R.obj = unitsObj ∧ L.obj = groupObj) ∧
    (∀ x : Nˣ, x = 1) ∧ Nonempty (GP N ≃* Z) ∧
    (∀ x : twoˣ, x = 1) ∧ Subsingleton (GP two) :=
  ⟨⟨_, _, ⟨rightAdj⟩, ⟨leftAdj⟩, rfl, rfl⟩, natUnits, ⟨integers⟩, twoUnits, twoGroup⟩
