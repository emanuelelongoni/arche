import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w t
namespace Arche.Lessons.Adjunctions.Cocompletion
variable {C : Type u} [SmallCategory C] (P : Cᵒᵖ ⥤ Type u)

abbrev diagram := (Functor.Elements.π P).leftOp ⋙ yoneda

def hats : Cocone (diagram P) where
  pt := P
  ι :=
    { app j := yonedaEquiv.symm j.unop.val
      naturality := by
        intro i j f
        dsimp [diagram]
        rw [Category.comp_id, yonedaEquiv_symm_naturality_left]
        exact congrArg yonedaEquiv.symm f.unop.map_val }

-- Local proof of the density prerequisite.
def density : IsColimit (hats P) where
  desc s :=
    { app X := ↾fun x => yonedaEquiv (s.ι.app (op (P.elementsMk X x)))
      naturality := by
        intro X Y f
        ext x
        have h := s.w (Quiver.Hom.op (Functor.Elements.homMk (x := P.elementsMk X x)
          (y := P.elementsMk Y (P.map f x)) f rfl))
        dsimp [diagram, hats] at h ⊢
        exact (congrArg yonedaEquiv h.symm).trans
          (yonedaEquiv_naturality' (s.ι.app (op (P.elementsMk X x))) f).symm }
  fac s j := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    change yonedaEquiv (s.ι.app (op (P.elementsMk _ (yonedaEquiv
      (yonedaEquiv.symm j.unop.val))))) = _
    rw [Equiv.apply_symm_apply]
  uniq s m hm := by
    ext X x
    have h := congrArg yonedaEquiv (hm (op (P.elementsMk X x)))
    rw [yonedaEquiv_comp] at h
    change m.app X (yonedaEquiv (yonedaEquiv.symm x)) = _ at h
    rw [Equiv.apply_symm_apply] at h
    exact h

set_option backward.isDefEq.respectTransparency false
variable {E : Type v} [Category.{u} E] [HasColimitsOfSize.{u,u} E]
  (F : C ⥤ E)

abbrev N : E ⥤ Cᵒᵖ ⥤ Type u := yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj F.op
abbrev D := (Functor.Elements.π P).leftOp ⋙ F

def family {T : E} (g : P ⟶ (N F).obj T) : Cocone (D P F) where
  pt := T
  ι := {
    app j := g.app j.unop.obj j.unop.val
    naturality := by
      intro i j f
      have h := g.naturality_apply f.unop.hom j.unop.val
      rw [f.unop.map_val] at h
      exact h.symm.trans (Category.comp_id (X := F.obj i.unop.obj.unop) (Y := T) _).symm }

def bij (T : E) : (colimit (D P F) ⟶ T) ≃ (P ⟶ (N F).obj T) where
  toFun m := {
    app X := ↾fun x => colimit.ι (D P F) (op (P.elementsMk X x)) ≫ m
    naturality := by
      intro X Y f
      ext x
      have h := colimit.w (D P F) (Quiver.Hom.op
        (Functor.Elements.homMk (x := P.elementsMk X x)
          (y := P.elementsMk Y (P.map f x)) f rfl))
      exact (congrArg (fun q => q ≫ m) h.symm).trans (Category.assoc _ _ _) }
  invFun g := colimit.desc _ (family P F g)
  left_inv m := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc]
    rfl
  right_inv g := by
    ext X x
    exact colimit.ι_desc (family P F g) (op (P.elementsMk X x))

theorem natural : ∀ (P : Cᵒᵖ ⥤ Type u) (T T' : E) (g : T ⟶ T') (h : colimit (D P F) ⟶ T),
    bij P F T' (h ≫ g) = bij P F T h ≫ (N F).map g := by
  intro P T T' g h
  ext X x
  exact (Category.assoc _ h g).symm

abbrev L := Adjunction.leftAdjointOfEquiv (G := N F)
  (F_obj := fun P => colimit (D P F)) (fun P => bij P F) (natural F)

def adj := Adjunction.adjunctionOfEquivLeft (G := N F)
  (F_obj := fun P => colimit (D P F)) (fun P => bij P F) (natural F)

lemma move {P Q : Cᵒᵖ ⥤ Type u} (a : P ⟶ Q) (j : P.Elementsᵒᵖ) :
    colimit.ι (D P F) j ≫ (L F).map a =
    colimit.ι (D Q F) (a.mapElements.op.obj j) := by
  change _ ≫ colimit.desc _ (family P F (a ≫ bij Q F _ (𝟙 _))) = _
  rw [colimit.ι_desc]
  exact Category.comp_id _

-- The map representing evaluation at the identity.
def onY : F ⟶ yoneda ⋙ L F where
  app c := colimit.ι (D (yoneda.obj c) F)
    (op ((yoneda.obj c).elementsMk (op c) (𝟙 c)))
  naturality c d f := by
    rw [Functor.comp_map, move]
    let i := (yoneda.obj d).elementsMk (op d) (𝟙 d)
    let j := (yoneda.obj d).elementsMk (op c) (yoneda.map f |>.app (op c) (𝟙 c))
    exact colimit.w (D (yoneda.obj d) F) (Quiver.Hom.op
      (Functor.Elements.homMk (x := i) (y := j) f.op (by change f ≫ 𝟙 d = 𝟙 c ≫ f; simp)))

def onYIso : yoneda ⋙ L F ≅ F := by
  have : ∀ c, IsIso ((onY F).app c) := by
    intro c
    apply isIso_of_coyoneda_map_bijective
    intro T
    exact ((bij (yoneda.obj c) F T).trans yonedaEquiv).bijective
  have : IsIso (onY F) := NatIso.isIso_of_isIso_app _
  exact (asIso (onY F)).symm

variable (G : (Cᵒᵖ ⥤ Type u) ⥤ E) [PreservesColimitsOfSize.{u,u} G]
  (e : yoneda ⋙ G ≅ F)

abbrev changeDiagram : D P F ≅ diagram P ⋙ G :=
  Functor.isoWhiskerLeft (Functor.Elements.π P).leftOp e.symm ≪≫
    (Functor.associator _ _ _).symm

def uniqueAt : colimit (D P F) ≅ G.obj P :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    ((IsColimit.precomposeHomEquiv (changeDiagram P F G e) _).symm
      (isColimitOfPreserves G (density P)))

lemma leg (j : P.Elementsᵒᵖ) :
    colimit.ι (D P F) j ≫ (uniqueAt P F G e).hom =
      e.inv.app j.unop.obj.unop ≫ G.map (yonedaEquiv.symm j.unop.val) := by
  let s := (Cocone.precompose (changeDiagram P F G e).hom).obj (G.mapCocone (hats P))
  refine (colimit.ι_desc s j).trans ?_
  simp [s, changeDiagram, hats]

def uniqueIso : L F ≅ G :=
  NatIso.ofComponents (fun P => uniqueAt P F G e) (by
    intro P Q a
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc, move, leg, ← Category.assoc, leg, Category.assoc,
      ← G.map_comp, yonedaEquiv_symm_naturality_right]
    rfl)

/-- cat.adjunction.cocompletion.proof. The elements colimits yield the left
adjoint, its restriction to representables, and uniqueness among extensions. -/
theorem cocompletion :
    Nonempty (L F ⊣ N F) ∧ PreservesColimitsOfSize.{u,u} (L F) ∧
    Nonempty (yoneda ⋙ L F ≅ F) ∧
    ∀ (G : (Cᵒᵖ ⥤ Type u) ⥤ E) [PreservesColimitsOfSize.{u,u} G],
      (yoneda ⋙ G ≅ F) → Nonempty (L F ≅ G) := by
  have : (L F).IsLeftAdjoint := ⟨_, ⟨adj F⟩⟩
  exact ⟨⟨adj F⟩, inferInstance, ⟨onYIso F⟩, fun G _ e => ⟨uniqueIso F G e⟩⟩
