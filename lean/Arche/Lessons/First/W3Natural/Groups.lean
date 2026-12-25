import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
Making groups abelian is a functor, and it does not keep monic arrows. The centre is no functor.
In Lean `f ≫ g` is the prose `g ∘ f`. Mathlib's quotient `Group.Abelianization G` is `G ⧸ commutator G`, the
prose `G / G'`, and `Group.Abelianization.of` is the projection `π_G`. Mathlib's maps between abelianisations
and its functor are not used, only the universal property, which the prose cites.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Natural.Groups

open CategoryTheory Equiv

universe u v

/-! ### The abelianisation -/

section Abelianisation

variable {G H K : Type u} [Group G] [Group H] [Group K]

/-- The projection `π_G : G → G^ab`. -/
abbrev proj (G : Type u) [Group G] : G →* Group.Abelianization G := Group.Abelianization.of

/-- Step 1. `π_H ∘ f` has an abelian target, so it factors through `π_G`. -/
def induced (f : G →* H) : Group.Abelianization G →* Group.Abelianization H :=
  Group.Abelianization.lift ((proj H).comp f)

/-- Step 1. The equation for `f^ab`. -/
theorem induced_comp (f : G →* H) : (induced f).comp (proj G) = (proj H).comp f :=
  MonoidHom.ext fun x => Group.Abelianization.lift_apply_of ((proj H).comp f) x

/-- Step 1. The equation determines `f^ab`. -/
theorem induced_unique (f : G →* H) (k : Group.Abelianization G →* Group.Abelianization H)
    (hk : k.comp (proj G) = (proj H).comp f) : k = induced f :=
  Group.Abelianization.hom_ext _ _ (hk.trans (induced_comp f).symm)

/-- Step 2. The identity satisfies the equation that determines `(1_G)^ab`. -/
theorem induced_id : induced (MonoidHom.id G) = MonoidHom.id (Group.Abelianization G) :=
  (induced_unique (MonoidHom.id G) (MonoidHom.id (Group.Abelianization G)) rfl).symm

/-- Step 2. `g^ab ∘ f^ab` satisfies the equation that determines `(g ∘ f)^ab`. -/
theorem induced_comp_induced (g : H →* K) (f : G →* H) :
    induced (g.comp f) = (induced g).comp (induced f) := by
  refine (induced_unique (g.comp f) ((induced g).comp (induced f)) ?_).symm
  calc
    ((induced g).comp (induced f)).comp (proj G) = (induced g).comp ((induced f).comp (proj G)) := rfl
    _ = (induced g).comp ((proj H).comp f) := by rw [induced_comp]
    _ = ((induced g).comp (proj H)).comp f := rfl
    _ = (proj K).comp (g.comp f) := by rw [induced_comp]; rfl

end Abelianisation

/-- Part (b). The functor `G ↦ G^ab`, `f ↦ f^ab` from groups to abelian groups. -/
def abel : GrpCat.{u} ⥤ CommGrpCat.{u} where
  obj G := CommGrpCat.of (Group.Abelianization G)
  map f := CommGrpCat.ofHom (induced f.hom)
  map_id G := by
    apply CommGrpCat.hom_ext
    exact induced_id
  map_comp f g := by
    apply CommGrpCat.hom_ext
    exact induced_comp_induced g.hom f.hom

/-- Step 3, part (c). The projections as a natural transformation from the identity functor. -/
def projections : 𝟭 GrpCat.{u} ⟶ abel ⋙ forget₂ CommGrpCat.{u} GrpCat.{u} where
  app G := GrpCat.ofHom (proj G)
  naturality G H f := by
    apply GrpCat.hom_ext
    exact (induced_comp f.hom).symm

/-- `cat.natural.abelianisation.proof`.
(a) There is exactly one homomorphism `k` with `k ∘ π_G = π_H ∘ f`, and it sends `xG'` to `f(x)H'`.
(b) The functor `abel` has the values `G^ab`, and `abel f` is the homomorphism of part (a).
(c) The components of the natural transformation `projections` are the `π_G`. -/
theorem abelianisation :
    (∀ (G H : Type u) [Group G] [Group H] (f : G →* H),
      (∃! k : Group.Abelianization G →* Group.Abelianization H, k.comp (proj G) = (proj H).comp f) ∧
      ∀ k : Group.Abelianization G →* Group.Abelianization H, k.comp (proj G) = (proj H).comp f →
        ∀ x : G, k (QuotientGroup.mk' (commutator G) x) = QuotientGroup.mk' (commutator H) (f x)) ∧
    ((∀ G : GrpCat.{u}, abel.obj G = CommGrpCat.of (Group.Abelianization G)) ∧
      ∀ (G H : GrpCat.{u}) (f : G ⟶ H), (abel.map f).hom.comp (proj G) = (proj H).comp f.hom) ∧
    ∀ G : GrpCat.{u}, (projections.app G).hom = proj G :=
  ⟨fun _ _ _ _ f => ⟨⟨induced f, induced_comp f, induced_unique f⟩,
      fun _ hk x => DFunLike.congr_fun hk x⟩,
    ⟨fun _ => rfl, fun _ _ f => induced_comp f.hom⟩, fun _ => rfl⟩

/-! ### Monic arrows are not kept -/

/-- The inclusion `i : A₃ → S₃`. -/
def incl : GrpCat.of (alternatingGroup (Fin 3)) ⟶ GrpCat.of (Perm (Fin 3)) :=
  GrpCat.ofHom (alternatingGroup (Fin 3)).subtype

theorem incl_injective : Function.Injective incl := fun _ _ h => Subtype.ext h

/-- An injective homomorphism is monic. -/
theorem mono_of_injective {A B : GrpCat.{u}} (i : A ⟶ B) (hi : Function.Injective i) : Mono i :=
  ⟨fun _ _ same => GrpCat.ext fun x => hi (ConcreteCategory.congr_hom same x)⟩

/-- `A₃` is abelian. -/
theorem rotations_commute (a b : alternatingGroup (Fin 3)) : a * b = b * a := by
  revert a b
  decide

/-- So the projection of `A₃` onto its abelianisation is a bijection. -/
theorem proj_rotations : Function.Bijective (proj (alternatingGroup (Fin 3))) := by
  let id' : Group.Abelianization (alternatingGroup (Fin 3)) →* alternatingGroup (Fin 3) :=
    letI : CommGroup (alternatingGroup (Fin 3)) := { mul_comm := rotations_commute }
    Group.Abelianization.lift (MonoidHom.id _)
  have back : ∀ a, id' (proj _ a) = a := fun a => rfl
  exact ⟨Function.LeftInverse.injective back, Group.Abelianization.surjective_of _⟩

theorem card_rotations : Nat.card (Group.Abelianization (alternatingGroup (Fin 3))) = 3 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ proj_rotations), Nat.card_eq_fintype_card]
  decide

/-- The derived subgroup of `S₃` is `A₃`: each even permutation is a commutator, and commutators are
even. -/
theorem derived : commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) := by
  refine le_antisymm alternatingGroup.commutator_perm_le fun s hs => ?_
  have found : ∀ s : Perm (Fin 3), Perm.sign s = 1 → ∃ a b, a * b * a⁻¹ * b⁻¹ = s := by decide
  obtain ⟨a, b, rfl⟩ := found s hs
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

/-- `F(i)` sends every element to the neutral element. -/
theorem abel_incl (z : Group.Abelianization (alternatingGroup (Fin 3))) : (abel.map incl).hom z = 1 := by
  obtain ⟨x, rfl⟩ := Group.Abelianization.surjective_of _ z
  have inside : incl x ∈ commutator (Perm (Fin 3)) := by
    rw [derived]
    exact x.2
  have value : (abel.map incl).hom (proj _ x) = proj (Perm (Fin 3)) (incl x) :=
    DFunLike.congr_fun (induced_comp incl.hom) x
  exact value.trans ((QuotientGroup.eq_one_iff _).mpr inside)

/-- The homomorphism `v` that sends everything to the neutral element. -/
def collapse (A : CommGrpCat.{u}) : A ⟶ A := CommGrpCat.ofHom 1

/-- `cat.natural.false-monic.witness`. The inclusion `i` is injective and monic, `A₃^ab` has three
elements, the derived subgroup of `S₃` is `A₃`, `F(i)` is constant, `u = 1` and `v` are different and
`F(i) ∘ u = F(i) ∘ v`, so `F(i)` is not monic. The last part is the negation of the claim. -/
theorem falseMonic :
    Function.Injective incl ∧ Mono incl ∧
    Nat.card (abel.obj (GrpCat.of (alternatingGroup (Fin 3)))) = 3 ∧
    commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) ∧
    (∀ z : abel.obj (GrpCat.of (alternatingGroup (Fin 3))), abel.map incl z = 1) ∧
    𝟙 (abel.obj (GrpCat.of (alternatingGroup (Fin 3)))) ≠ collapse _ ∧
    𝟙 _ ≫ abel.map incl = collapse _ ≫ abel.map incl ∧
    ¬ Mono (abel.map incl) ∧
    ¬ ∀ (C D : Type 1) [Category.{0} C] [Category.{0} D] (F : C ⥤ D) (A B : C) (f : A ⟶ B),
      Mono f → Mono (F.map f) := by
  have monic : Mono incl := mono_of_injective incl incl_injective
  have ne : 𝟙 (abel.obj (GrpCat.of (alternatingGroup (Fin 3)))) ≠ collapse _ := fun same => by
    have trivial : Subsingleton (Group.Abelianization (alternatingGroup (Fin 3))) :=
      subsingleton_of_forall_eq 1 fun z => ConcreteCategory.congr_hom same z
    have one := card_rotations
    rw [Nat.card_unique] at one
    omega
  have eq : 𝟙 _ ≫ abel.map incl = collapse _ ≫ abel.map incl :=
    CommGrpCat.ext fun z => (abel_incl z).trans (map_one (abel.map incl).hom).symm
  have no : ¬ Mono (abel.map incl) := fun m => ne (m.right_cancellation _ _ eq)
  exact ⟨incl_injective, monic, card_rotations, derived, abel_incl, ne, eq, no,
    fun claim => no (claim _ _ abel _ _ incl monic)⟩

/-! ### The centre -/

/-- `s : C → S₃` sends `-1` to the transposition `(1 2)`; the points are called `0, 1, 2` here, and
`C = {1, -1}` is the group of units of `ℤ`. -/
def s : ℤˣ →* Perm (Fin 3) where
  toFun c := if c = -1 then swap 0 1 else 1
  map_one' := by decide
  map_mul' := by decide

/-- `r ∘ s = 1_C`, where `r` is the sign. -/
theorem sign_s : Perm.sign.comp s = MonoidHom.id ℤˣ := by
  ext c
  revert c
  decide

/-- The centre of `S₃` is trivial. -/
theorem centre_S3 (z : Perm (Fin 3)) (hz : z ∈ Subgroup.center (Perm (Fin 3))) : z = 1 := by
  have all : ∀ z : Perm (Fin 3), (∀ g, g * z = z * g) → z = 1 := by decide
  exact all z (Subgroup.mem_center_iff.mp hz)

/-- The group `C` in the universe `u`. -/
abbrev C : GrpCat.{u} := GrpCat.of (ULift.{u} ℤˣ)
/-- The group `S₃` in the universe `u`. -/
abbrev S3 : GrpCat.{u} := GrpCat.of (ULift.{u} (Perm (Fin 3)))

/-- `s` in the universe `u`. -/
def sArrow : C.{u} ⟶ S3.{u} :=
  GrpCat.ofHom (MulEquiv.ulift.symm.toMonoidHom.comp (s.comp MulEquiv.ulift.toMonoidHom))
/-- `r` in the universe `u`. -/
def rArrow : S3.{u} ⟶ C.{u} :=
  GrpCat.ofHom (MulEquiv.ulift.symm.toMonoidHom.comp (Perm.sign.comp MulEquiv.ulift.toMonoidHom))

theorem r_s : sArrow.{u} ≫ rArrow = 𝟙 C :=
  GrpCat.ext fun c => ULift.ext (DFunLike.congr_fun sign_s c.down)

/-- An identity that passes through a group with one element: that group has only one element. -/
theorem one_element {A B : GrpCat.{u}} (S : A ⟶ B) (R : B ⟶ A) (id : S ≫ R = 𝟙 A)
    (one : ∀ b b' : B, b = b') (a a' : A) : a = a' :=
  calc
    a = R (S a) := (ConcreteCategory.congr_hom id a).symm
    _ = R (S a') := congrArg R (one _ _)
    _ = a' := ConcreteCategory.congr_hom id a'

/-- `cat.natural.false-centre.witness`. No functor `F` from groups to groups has `F(G) ≅ Z(G)` for every
`G`; nothing is assumed about `F` on homomorphisms. The second part is the last sentence of the prose:
`-1` is central in `C`, and `s(-1)`, the transposition, is not central in `S₃`. -/
theorem falseCentre :
    (¬ ∃ F : GrpCat.{u} ⥤ GrpCat.{u},
      ∀ G : GrpCat.{u}, Nonempty (F.obj G ≅ GrpCat.of (Subgroup.center G))) ∧
    (-1 : ℤˣ) ∈ Subgroup.center ℤˣ ∧ s (-1) = swap 0 1 ∧
      swap 0 1 ∉ Subgroup.center (Perm (Fin 3)) := by
  refine ⟨fun ⟨F, hF⟩ => ?_, Subgroup.mem_center_iff.mpr fun g => mul_comm g _, rfl, fun central => ?_⟩
  · have kept : F.map sArrow ≫ F.map rArrow = 𝟙 (F.obj C) := by
      rw [← F.map_comp, r_s, F.map_id]
    obtain ⟨eS⟩ := hF S3
    obtain ⟨eC⟩ := hF C
    have oneS : ∀ b b' : F.obj S3, b = b' := fun b b' => by
      have centre : ∀ z : Subgroup.center S3.{u}, z = 1 := fun z => by
        apply Subtype.ext
        refine ULift.ext (centre_S3 _ (Subgroup.mem_center_iff.mpr fun g => ?_))
        exact congrArg ULift.down (Subgroup.mem_center_iff.mp z.2 ⟨g⟩)
      have same : eS.hom b = eS.hom b' := (centre _).trans (centre _).symm
      calc
        b = eS.inv (eS.hom b) := (GrpCat.inv_hom_apply eS b).symm
        _ = eS.inv (eS.hom b') := congrArg eS.inv same
        _ = b' := GrpCat.inv_hom_apply eS b'
    have oneC := one_element _ _ kept oneS
    -- `Z(C) = C` has two elements.
    let one : Subgroup.center C.{u} := 1
    let minus : Subgroup.center C.{u} :=
      ⟨ULift.up (-1), Subgroup.mem_center_iff.mpr fun g => mul_comm g _⟩
    have same : one = minus := by
      calc
        one = eC.hom (eC.inv one) := (GrpCat.hom_inv_apply eC one).symm
        _ = eC.hom (eC.inv minus) := congrArg eC.hom (oneC _ _)
        _ = minus := GrpCat.hom_inv_apply eC minus
    have units : (1 : ℤˣ) = -1 := congrArg (fun z : Subgroup.center C.{u} => z.1.down) same
    exact absurd units (by decide)
  · exact absurd (centre_S3 _ central) (by decide)

end Arche.Lessons.First.W3Natural.Groups
