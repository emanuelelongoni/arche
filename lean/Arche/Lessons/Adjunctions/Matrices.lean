import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Matrices
universe v w u t j k
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
variable {F F' : C ⥤ D} {G : D ⥤ C}

structure Size (K : Type u) where
  n : ℕ

variable (K : Type u) [Field K]

instance : Category (Size K) where
  Hom X Y := Matrix (Fin Y.n) (Fin X.n) K
  id _ := 1
  comp f g := g * f
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm

def realize : Size K ⥤ FGModuleCat.{u} K where
  obj X := FGModuleCat.of K (Fin X.n → K)
  map {X Y} f := FGModuleCat.ofHom (Matrix.toLin' (f : Matrix (Fin Y.n) (Fin X.n) K))
  map_id _X := FGModuleCat.hom_ext (Matrix.toLin'_one)
  map_comp f g := FGModuleCat.hom_ext (Matrix.toLin'_mul g f)

lemma faithful : (realize K).Faithful := by
  constructor
  intro X Y f g h
  apply Matrix.toLin'.injective
  exact congrArg (fun k : (realize K).obj X ⟶ (realize K).obj Y => k.hom.hom) h

lemma full : (realize K).Full := by
  constructor
  intro X Y k
  obtain ⟨m, hm⟩ := Matrix.toLin'.surjective
    (k.hom.hom : (Fin X.n → K) →ₗ[K] (Fin Y.n → K))
  exact ⟨m, FGModuleCat.hom_ext hm⟩

def coordinates (V : FGModuleCat.{u} K) :
    (realize K).obj ⟨Module.finrank K V⟩ ≅ V :=
  (Module.finBasis K V).equivFun.symm.toFGModuleCatIso

/-- cat.adjunction.eg-matrices -/
theorem matrixEquivalence : (realize K).IsEquivalence :=
  ⟨faithful K, full K, ⟨fun V => ⟨_, ⟨coordinates K V⟩⟩⟩⟩

-- Coordinate changes compare any two quasi-inverses.
lemma compare {P Q : FGModuleCat.{u} K ⥤ Size K}
    (p : P ⋙ realize K ≅ 𝟭 _) (q : Q ⋙ realize K ≅ 𝟭 _) : Nonempty (P ≅ Q) := by
  have := matrixEquivalence K
  let e := p ≪≫ q.symm
  let i (X : FGModuleCat.{u} K) : P.obj X ≅ Q.obj X := (realize K).preimageIso (e.app X)
  refine ⟨NatIso.ofComponents i ?_⟩
  intro X Y f
  apply (realize K).map_injective
  simp only [Functor.map_comp, i, Functor.preimageIso, Functor.map_preimage]
  exact e.hom.naturality f

/-- cat.adjunction.eg-matrices, action on column vectors. -/
theorem action (X Y : Size K) (m : Matrix (Fin Y.n) (Fin X.n) K) (x : Fin X.n → K) :
    ((realize K).map (X := X) (Y := Y) m).hom.hom x = m.mulVec x :=
  Matrix.toLin'_apply m x

/-- cat.adjunction.eg-matrices, the bases supplied by a quasi-inverse. -/
theorem basisOfInverse (P : FGModuleCat.{u} K ⥤ Size K)
    (p : P ⋙ realize K ≅ 𝟭 _) (V : FGModuleCat.{u} K) :
    Nonempty (Module.Basis (Fin (P.obj V).n) K V) := by
  let e : V ≃ₗ[K] (Fin (P.obj V).n → K) := FGModuleCat.isoToLinearEquiv (p.app V).symm
  exact ⟨Module.Basis.ofEquivFun e⟩

end Arche.Lessons.Adjunctions.Matrices
