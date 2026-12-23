import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Limits
universe v w u t j k
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
variable {F F' : C ⥤ D} {G : D ⥤ C}

variable {J : Type j} [Category.{k} J] {K : J ⥤ D} {c : Cone K}

/-- Transpose the legs at a fixed vertex. -/
def legs (a : F ⊣ G) (A : C) (K : J ⥤ D) :
    ((Functor.const J).obj (F.obj A) ⟶ K) ≃ ((Functor.const J).obj A ⟶ K ⋙ G) where
  toFun p :=
    { app i := a.homEquiv _ _ (p.app i)
      naturality i l e := by
        have h : p.app i ≫ K.map e = p.app l := by simpa using (p.naturality e).symm
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp, Functor.comp_map,
          ← a.homEquiv_naturality_right, h] }
  invFun p :=
    { app i := (a.homEquiv _ _).symm (p.app i)
      naturality i l e := by
        have h : p.app i ≫ G.map (K.map e) = p.app l := by simpa using (p.naturality e).symm
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp,
          ← a.homEquiv_naturality_right_symm, h] }
  left_inv p := by ext; simp
  right_inv p := by ext; simp

def arrows (a : F ⊣ G) (h : IsLimit c) : IsLimit (G.mapCone c) := by
  let E (A : C) := (a.homEquiv A c.pt).symm.trans (h.homEquiv.trans (legs a A K))
  have leg {A : C} (u : A ⟶ G.obj c.pt) (i : J) :
      (E A u).app i = u ≫ G.map (c.π.app i) := by
    change a.homEquiv _ _ ((a.homEquiv _ _).symm u ≫ c.π.app i) = _
    rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply]
  refine { lift := fun s => (E s.pt).symm s.π
           fac := ?_
           uniq := ?_ }
  · intro s i
    change _ ≫ G.map (c.π.app i) = _
    rw [← leg, Equiv.apply_symm_apply]
  · intro s m hm
    apply (E s.pt).injective
    rw [Equiv.apply_symm_apply]
    ext i
    exact (leg m i).trans (hm i)

def cones (a : F ⊣ G) (h : IsLimit c) : IsLimit (G.mapCone c) := by
  let d (s : Cone (K ⋙ G)) : Cone K :=
    { pt := F.obj s.pt
      π :=
        { app i := F.map (s.π.app i) ≫ a.counit.app (K.obj i)
          naturality i l e := by
            change 𝟙 _ ≫ _ = _ ≫ K.map e
            have he : s.π.app i ≫ G.map (K.map e) = s.π.app l := s.w e
            rw [Category.id_comp, Category.assoc, ← a.counit_naturality, ← Category.assoc, ← F.map_comp, he] } }
  refine { lift := fun s => a.unit.app s.pt ≫ G.map (h.lift (d s))
           fac := ?_
           uniq := ?_ }
  · intro s i
    change a.homEquiv _ _ (h.lift (d s)) ≫ G.map (c.π.app i) = _
    rw [← a.homEquiv_naturality_right, h.fac]
    exact (a.homEquiv _ _).apply_symm_apply _
  · intro s m hm
    have eq : (a.homEquiv _ _).symm m = h.lift (d s) := by
      apply h.hom_ext
      intro i
      rw [h.fac, ← a.homEquiv_naturality_right_symm]
      exact congrArg (a.homEquiv _ _).symm (hm i)
    exact (a.homEquiv _ _).symm_apply_eq.mp eq

/-- cat.adjunction.limits.proof-by-arrows -/
theorem by_arrows (a : F ⊣ G) :
    (∀ {K : J ⥤ D} {c : Cone K}, IsLimit c → Nonempty (IsLimit (G.mapCone c))) ∧
    (∀ {K : J ⥤ C} {c : Cocone K}, IsColimit c → Nonempty (IsColimit (F.mapCocone c))) :=
  ⟨fun h => ⟨arrows a h⟩, fun h => ⟨isColimitOfOp (arrows a.op h.op)⟩⟩

/-- cat.adjunction.limits.proof-by-cones -/
theorem by_cones (a : F ⊣ G) :
    (∀ {K : J ⥤ D} {c : Cone K}, IsLimit c → Nonempty (IsLimit (G.mapCone c))) ∧
    (∀ {K : J ⥤ C} {c : Cocone K}, IsColimit c → Nonempty (IsColimit (F.mapCocone c))) :=
  ⟨fun h => ⟨cones a h⟩, fun h => ⟨isColimitOfOp (cones a.op h.op)⟩⟩

end Arche.Lessons.Adjunctions.Limits
