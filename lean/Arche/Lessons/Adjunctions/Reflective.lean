import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Reflective
universe v w u t j k
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
variable {F F' : C ⥤ D} {G : D ⥤ C}

lemma composite (a : F ⊣ G) {B B' : D} (h : B ⟶ B') :
    (a.homEquiv _ _).symm (G.map h) = a.counit.app B ≫ h :=
  a.counit_naturality h

-- The inverse natural family is represented by its value on the identity.
lemma detect {X Y : D} (f : X ⟶ Y) :
    (∀ Z : D, Function.Bijective (fun h : Y ⟶ Z => f ≫ h)) ↔ IsIso f := by
  constructor
  · intro h
    let e (Z : D) := Equiv.ofBijective _ (h Z)
    have rep (Z : D) (k : X ⟶ Z) : (e Z).symm k = (e X).symm (𝟙 X) ≫ k := by
      apply (h Z).1
      change e Z ((e Z).symm k) = f ≫ _ ≫ _
      rw [Equiv.apply_symm_apply, ← Category.assoc,
        show f ≫ (e X).symm (𝟙 X) = 𝟙 X from (e X).apply_symm_apply _, Category.id_comp]
    refine ⟨(e X).symm (𝟙 X), (e X).apply_symm_apply _, ?_⟩
    rw [← rep]
    exact (e Y).symm_apply_eq.mpr (Category.comp_id f).symm
  · intro hf Z
    exact (show (Y ⟶ Z) ≃ (X ⟶ Z) from
      { toFun h := f ≫ h
        invFun k := inv f ≫ k
        left_inv h := by simp
        right_inv k := by simp }).bijective

lemma right (a : F ⊣ G) :
    (G.Full ∧ G.Faithful) ↔ ∀ B, IsIso (a.counit.app B) := by
  constructor
  · rintro ⟨full, faithful⟩ B
    apply (detect _).mp
    intro Z
    have eq : (fun h : B ⟶ Z => a.counit.app B ≫ h) =
        (a.homEquiv (G.obj B) Z).symm ∘ G.map := funext fun h => (composite a h).symm
    erw [eq]
    exact (a.homEquiv _ _).symm.bijective.comp ⟨G.map_injective, G.map_surjective⟩
  · intro h
    have bij (B Z : D) : Function.Bijective (G.map : (B ⟶ Z) → _) := by
      have eq : (G.map : (B ⟶ Z) → _) =
          (a.homEquiv (G.obj B) Z) ∘ (fun k => a.counit.app B ≫ k) := by
        funext k
        rw [Function.comp_apply, ← composite, Equiv.apply_symm_apply]
      rw [eq]
      exact (a.homEquiv _ _).bijective.comp ((detect _).mpr (h B) Z)
    exact ⟨⟨(bij _ _).2⟩, ⟨fun e => (bij _ _).1 e⟩⟩

/-- cat.adjunction.reflective.proof -/
theorem criterion (a : F ⊣ G) :
    ((G.Full ∧ G.Faithful) ↔ ∀ B, IsIso (a.counit.app B)) ∧
    ((F.Full ∧ F.Faithful) ↔ ∀ A, IsIso (a.unit.app A)) := by
  refine ⟨right a, ?_, ?_⟩
  · rintro ⟨full, faithful⟩ A
    exact (isIso_op_iff _).mp ((right a.op).mp ⟨inferInstance, inferInstance⟩ (Opposite.op A))
  · intro h
    obtain ⟨full, faithful⟩ := (right a.op).mpr (fun X => (isIso_op_iff _).mpr (h X.unop))
    let l := (Functor.FullyFaithful.ofFullyFaithful F.op).unop
    exact ⟨l.full, l.faithful⟩

end Arche.Lessons.Adjunctions.Reflective
