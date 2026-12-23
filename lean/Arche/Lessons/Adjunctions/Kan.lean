import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w t
namespace Arche.Lessons.Adjunctions.Kan
set_option backward.isDefEq.respectTransparency false
variable {A : Type u} [SmallCategory A] {B : Type v} [Category.{u} B]
  {E : Type w} [Category.{t} E] [HasColimitsOfSize.{u,u} E]
  (K : A ⥤ B) (F : A ⥤ E)

abbrev D (b : B) := CostructuredArrow.proj K b ⋙ F

abbrev leg {a : A} {b : B} (f : K.obj a ⟶ b) : F.obj a ⟶ colimit (D K F b) :=
  colimit.ι (D K F b) (CostructuredArrow.mk f)

lemma compat {a a' : A} {b : B} (u : a ⟶ a') (f : K.obj a' ⟶ b) :
    F.map u ≫ leg K F f = leg K F (K.map u ≫ f) :=
  colimit.w (D K F b) (CostructuredArrow.homMk
    (f' := CostructuredArrow.mk (K.map u ≫ f)) (f := CostructuredArrow.mk f) u rfl)

def move {b b' : B} (h : b ⟶ b') : colimit (D K F b) ⟶ colimit (D K F b') :=
  colimit.desc (D K F b) {
    pt := colimit (D K F b')
    ι := {
      app j := leg K F (j.hom ≫ h)
      naturality := by
        intro i j g
        change F.map g.left ≫ leg K F (j.hom ≫ h) = _ ≫ 𝟙 _
        rw [Category.comp_id, compat, ← Category.assoc, CostructuredArrow.w g] } }

@[reassoc (attr := simp)]
lemma move_leg {a : A} {b b' : B} (f : K.obj a ⟶ b) (h : b ⟶ b') :
    leg K F f ≫ move K F h = leg K F (f ≫ h) := colimit.ι_desc _ _

abbrev L : B ⥤ E where
  obj b := colimit (D K F b)
  map h := move K F h
  map_id b := by
    apply colimit.hom_ext
    intro j
    change leg K F j.hom ≫ _ = _ ≫ 𝟙 _
    rw [move_leg, Category.comp_id, Category.comp_id]
    rfl
  map_comp f g := by
    apply colimit.hom_ext
    intro j
    change leg K F j.hom ≫ _ = leg K F j.hom ≫ _
    simp [Category.assoc]

def unit : F ⟶ K ⋙ L K F where
  app a := leg K F (𝟙 (K.obj a))
  naturality a a' u := by
    change F.map u ≫ _ = _ ≫ move K F (K.map u)
    rw [compat, move_leg, Category.id_comp, Category.comp_id]

variable {H : B ⥤ E}

def extend (s : F ⟶ K ⋙ H) : L K F ⟶ H where
  app b := colimit.desc (D K F b) {
    pt := H.obj b
    ι := {
      app j := s.app j.left ≫ H.map j.hom
      naturality := by
        intro i j g
        change F.map g.left ≫ _ = _ ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, s.naturality]
        simp [← H.map_comp, CostructuredArrow.w g] } }
  naturality b b' h := by
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc]
    change (leg K F j.hom ≫ move K F h) ≫ _ = _
    rw [move_leg]
    simp [leg, Category.assoc]

@[reassoc (attr := simp)]
lemma extend_leg (s : F ⟶ K ⋙ H) {a : A} {b : B} (f : K.obj a ⟶ b) :
    leg K F f ≫ (extend K F s).app b = s.app a ≫ H.map f := colimit.ι_desc _ _

def restrict (τ : L K F ⟶ H) := unit K F ≫ Functor.whiskerLeft K τ

def correspondence (H : B ⥤ E) : (L K F ⟶ H) ≃ (F ⟶ K ⋙ H) where
  toFun := restrict K F
  invFun := extend K F
  left_inv τ := by
    ext b j
    change leg K F j.hom ≫ _ = leg K F j.hom ≫ _
    rw [extend_leg]
    change (leg K F (𝟙 _) ≫ τ.app _) ≫ _ = _
    rw [Category.assoc, ← τ.naturality]
    change _ ≫ move K F j.hom ≫ _ = _
    simp
  right_inv s := by
    ext a
    change leg K F (𝟙 _) ≫ (extend K F s).app _ = _
    simp

def terminal [K.Full] [K.Faithful] (a : A) :
    IsTerminal (CostructuredArrow.mk (S := K) (𝟙 (K.obj a))) := by
  refine IsTerminal.ofUniqueHom (fun j => CostructuredArrow.homMk
    (K.preimage j.hom) (by simp)) ?_
  intro j m
  ext
  apply K.map_injective
  simpa using CostructuredArrow.w m

/-- cat.adjunction.kan.proof. Restriction at identities is natural and the
identity legs are invertible for a fully faithful functor. -/
theorem kan :
    (∀ (H H' : B ⥤ E) (τ : L K F ⟶ H) (g : H ⟶ H'),
      correspondence K F H' (τ ≫ g) =
        correspondence K F H τ ≫ Functor.whiskerLeft K g) ∧
    (∀ [K.Full] [K.Faithful], IsIso (unit K F)) := by
  constructor
  · intro H H' τ g
    ext a
    simp [correspondence, restrict]
  · intro _ _
    have : ∀ a, IsIso ((unit K F).app a) :=
      fun a => isIso_ι_of_isTerminal (terminal K a) (D K F (K.obj a))
    exact NatIso.isIso_of_isIso_app _
