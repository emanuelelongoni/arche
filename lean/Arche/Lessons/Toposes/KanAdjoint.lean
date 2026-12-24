import Arche.Lessons.Adjunctions.FourForms
import Arche.Lessons.Adjunctions.Kan
import Arche.Lessons.Adjunctions.Limits
import Arche.Lessons.Adjunctions.Unique

/-!
Extension along a functor is adjoint to restriction. The colimits `L` and the bijection of
transformations are those of cat.adjunction.kan. Mathlib's Kan extensions are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Toposes.KanAdjoint

open CategoryTheory CategoryTheory.Limits Opposite
open Arche.Lessons.Adjunctions

noncomputable section

universe u v v' w t j k

variable {A : Type u} [SmallCategory A] {B : Type v} [Category.{u} B] {C : Type v'} [Category.{u} C]
  (K : A ⥤ B) (E : Type w) [Category.{t} E]

/-- The restriction `K^*`, which sends `H` to `HK`. -/
abbrev res {A : Type u} [SmallCategory A] {B : Type v} [Category.{u} B] (K : A ⥤ B)
    (E : Type w) [Category.{t} E] : (B ⥤ E) ⥤ (A ⥤ E) := (Functor.whiskeringLeft A B E).obj K

variable {E}

/-! ### Step 1 -/

section Left

variable [HasColimitsOfSize.{u, u} E]

/-- Step 1. The bijection is composition with one transformation, the image of the identity. -/
theorem by_unit (F : A ⥤ E) {H : B ⥤ E} (τ : Kan.L K F ⟶ H) :
    Kan.correspondence K F H τ = Kan.unit K F ≫ (res K E).map τ := by
  have h := FourForms.evaluate (G := res K E) (fun H => Kan.correspondence K F H)
    (fun τ g => (Kan.kan K F).1 _ _ τ g) H τ
  have one : Kan.correspondence K F _ (𝟙 (Kan.L K F)) = Kan.unit K F := by
    ext a
    exact Category.comp_id _
  rw [h, one]

/-- Step 1. `η_F` is a universal arrow from `F` to `K^*`. -/
theorem universal (F : A ⥤ E) : FourForms.Universal (res K E) F (Kan.L K F) (Kan.unit K F) := by
  intro H
  have h := (Kan.correspondence K F H).bijective
  have e : (Kan.correspondence K F H : (Kan.L K F ⟶ H) → _) =
      fun τ => Kan.unit K F ≫ (res K E).map τ := funext fun τ => by_unit K F τ
  rwa [e] at h

/-- The bijections given by the universal arrows. -/
def bij (F : A ⥤ E) (H : B ⥤ E) : (Kan.L K F ⟶ H) ≃ (F ⟶ (res K E).obj H) :=
  Equiv.ofBijective _ (universal K F H)

theorem bij_natural (F : A ⥤ E) (H H' : B ⥤ E) (g : H ⟶ H') (τ : Kan.L K F ⟶ H) :
    bij K F H' (τ ≫ g) = bij K F H τ ≫ (res K E).map g := by
  change Kan.unit K F ≫ (res K E).map (τ ≫ g) = (Kan.unit K F ≫ (res K E).map τ) ≫ (res K E).map g
  rw [Functor.map_comp, Category.assoc]

/-- The functor `Lan_K`, with the values `L_F`. -/
def Lan : (A ⥤ E) ⥤ (B ⥤ E) := Adjunction.leftAdjointOfEquiv (bij K) (bij_natural K)

def lanAdj : Lan K ⊣ res K E := Adjunction.adjunctionOfEquivLeft (bij K) (bij_natural K)

theorem lan_unit (F : A ⥤ E) : (lanAdj K).unit.app F = Kan.unit K F := by
  have : (lanAdj K).unit.app F = bij K F _ (𝟙 (Kan.L K F)) := by
    simp [lanAdj, Adjunction.adjunctionOfEquivLeft]
    rfl
  rw [this]
  change Kan.unit K F ≫ (res K E).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id (Kan.unit K F)

end Left

/-- The arrows `F(a) → (Lan F)(b)` for `f : Ka → b`, for any candidate `R` with `η : F ⟹ RK`. -/
def below {F : A ⥤ E} {R : B ⥤ E} (η : F ⟶ K ⋙ R) (b : B) : Cocone (CostructuredArrow.proj K b ⋙ F) where
  pt := R.obj b
  ι :=
    { app j := η.app j.left ≫ R.map j.hom
      naturality i j g := by
        change F.map g.left ≫ η.app j.left ≫ R.map j.hom = (η.app i.left ≫ R.map i.hom) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, η.naturality, Category.assoc]
        change _ ≫ R.map (K.map g.left) ≫ _ = _
        rw [← R.map_comp, CostructuredArrow.w g] }

/-- The arrows `R(b) → F(a)` for `f : b → Ka`, for any `R` with `ε : RK ⟹ F`. -/
def above {F : A ⥤ E} {R : B ⥤ E} (ε : K ⋙ R ⟶ F) (b : B) : Cone (StructuredArrow.proj b K ⋙ F) where
  pt := R.obj b
  π :=
    { app j := R.map j.hom ≫ ε.app j.right
      naturality i j g := by
        change 𝟙 _ ≫ R.map j.hom ≫ ε.app j.right = (R.map i.hom ≫ ε.app i.right) ≫ F.map g.right
        rw [Category.id_comp, Category.assoc, ← ε.naturality]
        change _ = _ ≫ R.map (K.map g.right) ≫ _
        rw [← Category.assoc, ← R.map_comp, StructuredArrow.w g] }

section Left

variable [HasColimitsOfSize.{u, u} E]

/-- The value of `Lan_K F` at `b` is the colimit of the `F(a)` over the arrows `Ka → b`. -/
def lanValue (F : A ⥤ E) (b : B) : IsColimit (below K ((lanAdj K).unit.app F) b) := by
  refine (colimit.isColimit (Kan.D K F b)).ofIsoColimit (Cocone.ext (Iso.refl _) fun j => ?_)
  rw [lan_unit]
  have e : Kan.leg K F (𝟙 _) ≫ Kan.move K F j.hom = Kan.leg K F j.hom := by
    rw [Kan.move_leg, Category.id_comp]
  exact (Category.comp_id _).trans e.symm

end Left

/-! ### Step 2 -/

section Right

variable [HasLimitsOfSize.{u, u} E]

/-- `Ran_K F` is `Lan` for `K^op` and `E^op`. -/
def R (F : A ⥤ E) : B ⥤ E := ((Lan K.op (E := Eᵒᵖ)).obj F.op).unop

/-- Step 2. The bijection of Step 1 for `K^op`, read in the opposite direction. -/
def bij' (H : B ⥤ E) (F : A ⥤ E) : ((res K E).obj H ⟶ F) ≃ (H ⟶ R K F) where
  toFun σ := NatTrans.unop (((lanAdj K.op (E := Eᵒᵖ)).homEquiv F.op H.op).symm (NatTrans.op σ))
  invFun τ := NatTrans.unop ((lanAdj K.op (E := Eᵒᵖ)).homEquiv F.op H.op (NatTrans.op τ))
  left_inv σ := by
    change NatTrans.unop ((lanAdj K.op (E := Eᵒᵖ)).homEquiv F.op H.op
      (((lanAdj K.op (E := Eᵒᵖ)).homEquiv F.op H.op).symm (NatTrans.op σ))) = σ
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv τ := by
    exact congrArg NatTrans.unop (((lanAdj K.op (E := Eᵒᵖ)).homEquiv F.op H.op).symm_apply_apply
      (NatTrans.op τ))

theorem bij'_natural (H' H : B ⥤ E) (F : A ⥤ E) (f : H' ⟶ H) (σ : (res K E).obj H ⟶ F) :
    bij' K H' F ((res K E).map f ≫ σ) = f ≫ bij' K H F σ := by
  have := (lanAdj K.op (E := Eᵒᵖ)).homEquiv_naturality_right_symm (X := F.op) (Y := H.op) (Y' := H'.op)
    (NatTrans.op σ) (NatTrans.op f)
  exact congrArg NatTrans.unop this

/-- The functor `Ran_K`. -/
def Ran : (A ⥤ E) ⥤ (B ⥤ E) := Adjunction.rightAdjointOfEquiv (bij' K) (bij'_natural K)

def ranAdj : res K E ⊣ Ran K := Adjunction.adjunctionOfEquivRight (bij' K) (bij'_natural K)

theorem ran_counit (F : A ⥤ E) :
    (ranAdj K).counit.app F = NatTrans.unop ((lanAdj K.op (E := Eᵒᵖ)).unit.app F.op) := by
  have : (ranAdj K).counit.app F = (bij' K (R K F) F).symm (𝟙 _) := by
    simp [ranAdj, Adjunction.adjunctionOfEquivRight]
    rfl
  rw [this]
  change NatTrans.unop ((lanAdj K.op (E := Eᵒᵖ)).homEquiv F.op _ (𝟙 _)) = _
  rw [Adjunction.homEquiv_id]

/-- A colimit in `E^op` over the arrows `Ka → b` of `B^op` is a limit in `E` over the arrows `b → Ka`. -/
def ranValue (F : A ⥤ E) (b : B) : IsLimit (above K ((ranAdj K).counit.app F) b) := by
  have h := lanValue K.op F.op (op b)
  let turn (s : Cone (StructuredArrow.proj b K ⋙ F)) : Cocone (CostructuredArrow.proj K.op (op b) ⋙ F.op) :=
    { pt := op s.pt
      ι :=
        { app j := (s.π.app (StructuredArrow.mk (Y := j.left.unop) j.hom.unop)).op
          naturality i j g := by
            have e := s.w (StructuredArrow.homMk (f := StructuredArrow.mk (Y := j.left.unop) j.hom.unop)
              (f' := StructuredArrow.mk (Y := i.left.unop) i.hom.unop) g.left.unop
              (congrArg Quiver.Hom.unop (CostructuredArrow.w g)))
            change (F.map g.left.unop).op ≫ _ = _ ≫ 𝟙 _
            rw [Category.comp_id, ← op_comp]
            exact congrArg Quiver.Hom.op e } }
  have legs (j : StructuredArrow b K) : (above K ((ranAdj K).counit.app F) b).π.app j =
      ((below K.op ((lanAdj K.op (E := Eᵒᵖ)).unit.app F.op) (op b)).ι.app
        (CostructuredArrow.mk (Y := op j.right) j.hom.op)).unop := by
    change _ ≫ ((ranAdj K).counit.app F).app j.right = _
    rw [ran_counit]
    rfl
  refine
    { lift := fun s => (h.desc (turn s)).unop
      fac := fun s j => ?_
      uniq := fun s m hm => ?_ }
  · rw [legs]
    exact congrArg Quiver.Hom.unop (h.fac (turn s) (CostructuredArrow.mk (Y := op j.right) j.hom.op))
  · refine congrArg Quiver.Hom.unop (h.uniq (turn s) m.op fun j => ?_)
    have e := hm (StructuredArrow.mk (Y := j.left.unop) j.hom.unop)
    rw [legs] at e
    exact congrArg Quiver.Hom.op e

end Right

/-! ### Step 3 -/

/-- Step 3, part (d), for any left adjoints of the three restrictions. -/
theorem composite {B : Type u} [SmallCategory B] (K : A ⥤ B) (K' : B ⥤ C)
    {Λ : (A ⥤ E) ⥤ (B ⥤ E)} {Λ' : (B ⥤ E) ⥤ (C ⥤ E)} {Λ'' : (A ⥤ E) ⥤ (C ⥤ E)}
    (a : Λ ⊣ res K E) (a' : Λ' ⊣ res K' E) (a'' : Λ'' ⊣ res (K ⋙ K') E) : Nonempty (Λ'' ≅ Λ ⋙ Λ') := by
  -- `Lan_{K'} Lan_K` is left adjoint to `K^* K'^* = (K'K)^*`.
  have both : Λ ⋙ Λ' ⊣ res (K ⋙ K') E := a.comp a'
  obtain ⟨α, _, iso, _⟩ := Unique.units a'' both
  exact ⟨asIso α⟩

/-- cat.adjunction.kan-adjoint.proof, parts (a) to (d), with (d) for any left adjoints of the three
restrictions. -/
theorem kan_adjoint :
    -- (a), and (c) in this case
    (∀ [HasColimitsOfSize.{u, u} E], ∃ (Λ : (A ⥤ E) ⥤ (B ⥤ E)) (adj : Λ ⊣ res K E),
      (∀ F b, Nonempty (IsColimit (below K (adj.unit.app F) b))) ∧
      (∀ {J : Type j} [Category.{k} J] {D : J ⥤ B ⥤ E} {c : Cone D},
        IsLimit c → Nonempty (IsLimit ((res K E).mapCone c))) ∧
      ∀ {J : Type j} [Category.{k} J] {D : J ⥤ A ⥤ E} {c : Cocone D},
        IsColimit c → Nonempty (IsColimit (Λ.mapCocone c))) ∧
    -- (b), and (c) in this case
    (∀ [HasLimitsOfSize.{u, u} E], ∃ (P : (A ⥤ E) ⥤ (B ⥤ E)) (adj : res K E ⊣ P),
      (∀ F b, Nonempty (IsLimit (above K (adj.counit.app F) b))) ∧
      (∀ {J : Type j} [Category.{k} J] {D : J ⥤ B ⥤ E} {c : Cocone D},
        IsColimit c → Nonempty (IsColimit ((res K E).mapCocone c))) ∧
      ∀ {J : Type j} [Category.{k} J] {D : J ⥤ A ⥤ E} {c : Cone D},
        IsLimit c → Nonempty (IsLimit (P.mapCone c))) ∧
    -- (d)
    ∀ {B : Type u} [SmallCategory B] (K : A ⥤ B) (K' : B ⥤ C) {Λ : (A ⥤ E) ⥤ (B ⥤ E)}
      {Λ' : (B ⥤ E) ⥤ (C ⥤ E)} {Λ'' : (A ⥤ E) ⥤ (C ⥤ E)}, (Λ ⊣ res K E) → (Λ' ⊣ res K' E) →
      (Λ'' ⊣ res (K ⋙ K') E) → Nonempty (Λ'' ≅ Λ ⋙ Λ') :=
  ⟨⟨Lan K, lanAdj K, fun F b => ⟨lanValue K F b⟩, (Limits.by_arrows (lanAdj K)).1,
      (Limits.by_arrows (lanAdj K)).2⟩,
    ⟨Ran K, ranAdj K, fun F b => ⟨ranValue K F b⟩, (Limits.by_arrows (ranAdj K)).2,
      (Limits.by_arrows (ranAdj K)).1⟩,
    fun K K' => composite K K'⟩

end

end Arche.Lessons.Toposes.KanAdjoint
