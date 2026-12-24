import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Abelianisation
universe v w u t j k
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
variable {F F' : C ⥤ D} {G : D ⥤ C}

open Group.Abelianization

lemma factor {A B : Type u} [Group A] [CommGroup B] (f : A →* B) :
    commutator A ≤ f.ker ∧ ∃! h : Group.Abelianization A →* B, h.comp of = f := by
  have kills : commutator A ≤ f.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro x ⟨p,q,rfl⟩
    simp [MonoidHom.mem_ker, commutatorElement_def]
  refine ⟨kills, QuotientGroup.lift _ f (fun _ hx => kills hx), rfl, ?_⟩
  intro h hh
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := surjective_of A x
  exact DFunLike.congr_fun hh y

abbrev U := forget₂ CommGrpCat.{u} GrpCat.{u}
abbrev L := GrpCat.abelianize.{u}

def descend (A : GrpCat.{u}) (B : CommGrpCat.{u}) : (L.obj A ⟶ B) ≃ (A ⟶ U.obj B) :=
  Equiv.ofBijective (fun h => GrpCat.ofHom (h.hom.comp of)) (by
    constructor
    · intro h k eq
      apply CommGrpCat.hom_ext
      exact (factor (k.hom.comp of)).2.unique (congrArg GrpCat.Hom.hom eq) rfl
    · intro f
      obtain ⟨h,hh,_⟩ := (factor (B := B) f.hom).2
      exact ⟨CommGrpCat.ofHom h, GrpCat.hom_ext hh⟩)

def reflection : L.{u} ⊣ U.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := descend
      homEquiv_naturality_left_symm := by
        intro X Y B f g
        rw [Equiv.symm_apply_eq]
        have eq := (descend Y B).apply_symm_apply g
        ext x
        exact (ConcreteCategory.congr_hom eq (f x)).symm
      homEquiv_naturality_right := by intros; rfl }

def freeProduct (A B : GrpCat.{u}) := GrpCat.of (Monoid.Coprod A B)

def left (A B : GrpCat.{u}) : A ⟶ freeProduct A B := GrpCat.ofHom Monoid.Coprod.inl
def right (A B : GrpCat.{u}) : B ⟶ freeProduct A B := GrpCat.ofHom Monoid.Coprod.inr

def universalProduct (A B : GrpCat.{u}) :
    IsColimit (BinaryCofan.mk (left A B) (right A B)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => GrpCat.ofHom (Monoid.Coprod.lift f.hom g.hom))
    (fun f g => by ext; rfl) (fun f g => by ext; rfl)
    (fun f g m p q => by
      apply GrpCat.hom_ext
      apply Monoid.Coprod.hom_ext
      · exact congrArg GrpCat.Hom.hom p
      · exact congrArg GrpCat.Hom.hom q)

def sumLeft (A B : CommGrpCat.{u}) : A ⟶ CommGrpCat.of (A × B) :=
  CommGrpCat.ofHom (MonoidHom.inl A B)
def sumRight (A B : CommGrpCat.{u}) : B ⟶ CommGrpCat.of (A × B) :=
  CommGrpCat.ofHom (MonoidHom.inr A B)

def directSum (A B : CommGrpCat.{u}) :
    IsColimit (BinaryCofan.mk (sumLeft A B) (sumRight A B)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => CommGrpCat.ofHom (f.hom.coprod g.hom))
    (fun f g => CommGrpCat.hom_ext (MonoidHom.coprod_comp_inl _ _))
    (fun f g => CommGrpCat.hom_ext (MonoidHom.coprod_comp_inr _ _))
    (fun f g m p q => by
      subst f
      subst g
      exact CommGrpCat.hom_ext (MonoidHom.coprod_unique m.hom).symm)

def powers (n : ℕ) :
    Additive (Group.Abelianization (FreeGroup (Fin n))) ≃+ (Fin n → ℤ) :=
  FreeAddCommGroup.freeAddCommGroupEquivAdditive.symm.trans
    ((FreeAddCommGroup.equivFinsupp _).trans Finsupp.addEquivFunOnFinite)

/-- cat.adjunction.eg-abelianisation -/
theorem exampleClaims :
    (U.{u}.Full ∧ U.{u}.Faithful) ∧ IsIso reflection.{u}.counit ∧
    (∀ B : CommGrpCat.{u}, commutator B = ⊥) ∧
    PreservesColimitsOfSize.{u,u} L.{u} ∧
    (∀ A B : GrpCat.{u}, Nonempty (L.obj (freeProduct A B) ≅
      CommGrpCat.of (Group.Abelianization A × Group.Abelianization B))) ∧
    (∀ n : ℕ, Nonempty (Additive (Group.Abelianization (FreeGroup (Fin n))) ≃+ (Fin n → ℤ))) := by
  have adj : L.{u}.IsLeftAdjoint := ⟨_, ⟨reflection⟩⟩
  refine ⟨⟨inferInstance, inferInstance⟩, inferInstance,
    fun B => (commutator_eq_bot_iff B).mpr inferInstance, inferInstance, ?_, fun n => ⟨powers n⟩⟩
  intro A B
  have h := mapIsColimitOfPreservesOfIsColimit L _ _ (universalProduct A B)
  exact ⟨h.coconePointUniqueUpToIso (directSum (L.obj A) (L.obj B))⟩

end Arche.Lessons.Adjunctions.Abelianisation
