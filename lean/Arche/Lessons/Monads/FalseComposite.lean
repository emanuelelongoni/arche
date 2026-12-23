import Mathlib

namespace Arche.Lessons.Monads.FalseComposite

open CategoryTheory CategoryTheory.Limits AddCommGrpCat
noncomputable section

def tf : ObjectProperty AddCommGrpCat.{0} := fun A => HasUniqueDiv A
abbrev E := tf.FullSubcategory
abbrev H := tf.ι
abbrev G := forget AddCommGrpCat.{0}

def quotientObj (A : AddCommGrpCat.{0}) : E :=
  ⟨of (A ⧸ AddCommGroup.torsion A), inferInstanceAs (HasUniqueDiv (A ⧸ AddCommGroup.torsion A))⟩

lemma kills {A : AddCommGrpCat.{0}} {B : E} (g : A ⟶ H.obj B) :
    AddCommGroup.torsion A ≤ g.hom.ker := by
  intro x hx
  have : HasUniqueDiv (H.obj B) := B.property
  obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  change g.hom x = 0
  apply nsmul_right_injective hn.ne'
  dsimp only
  rw [← map_nsmul, e, map_zero, smul_zero]

def quotientHom (A : AddCommGrpCat.{0}) (B : E) :
    (quotientObj A ⟶ B) ≃ (A ⟶ H.obj B) where
  toFun g := ofHom (QuotientAddGroup.mk' (AddCommGroup.torsion A)) ≫ g.hom
  invFun g := ObjectProperty.homMk (ofHom (QuotientAddGroup.lift _ g.hom (kills g)))
  left_inv g := by
    apply H.map_injective
    ext x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective (s := AddCommGroup.torsion A) x
    rfl
  right_inv _ := rfl

@[instance_reducible]
def reflection : Reflective H where
  L := Adjunction.leftAdjointOfEquiv (G := H) quotientHom (by intros; rfl)
  adj := Adjunction.adjunctionOfEquivLeft (G := H) quotientHom (by intros; rfl)

theorem freeTF (X : Type) : tf (free.obj X) := by
  change HasUniqueDiv (FreeAddCommGroup X)
  constructor
  intro n hn x y h
  apply (FreeAddCommGroup.equivFinsupp X).injective
  apply nsmul_right_injective hn
  dsimp only
  rw [← map_nsmul, ← map_nsmul]; exact congrArg (FreeAddCommGroup.equivFinsupp X) h

def restricted : tf.lift free freeTF ⊣ H ⋙ G where
  unit := AddCommGrpCat.adj.unit
  counit := {
    app := fun B => ObjectProperty.homMk (AddCommGrpCat.adj.counit.app (H.obj B))
    naturality := by
      intro X Y g
      apply H.map_injective
      exact AddCommGrpCat.adj.counit.naturality (H.map g) }
  left_triangle_components X := by
    apply H.map_injective
    exact AddCommGrpCat.adj.left_triangle_components X
  right_triangle_components B := AddCommGrpCat.adj.right_triangle_components (H.obj B)

-- The variety theorem's split quotient argument specialized to abelian groups.
lemma preserves {A B : AddCommGrpCat.{0}} (f g : A ⟶ B) [hs : G.IsSplitPair f g] :
    PreservesColimit (parallelPair f g) G := by
  obtain ⟨Z,p,⟨s⟩⟩ := hs.splittable
  let K := (f.hom - g.hom).range
  let Q := of (B ⧸ K)
  let q : B ⟶ Q := ofHom (QuotientAddGroup.mk' K)
  have w : f ≫ q = g ≫ q := by
    ext x
    apply Eq.symm
    apply QuotientAddGroup.eq.mpr
    exact ⟨x, by simp [sub_eq_neg_add]; rfl⟩
  have col : IsColimit (Cofork.ofπ q w) := by
    refine Cofork.IsColimit.mk _ (fun c => ofHom (QuotientAddGroup.lift K c.π.hom ?_)) ?_ ?_
    · intro y hy
      obtain ⟨x,rfl⟩ := hy
      change c.π.hom (f.hom x - g.hom x) = 0
      rw [map_sub, sub_eq_zero]
      exact ConcreteCategory.congr_hom c.condition x
    · intro c
      rfl
    · intro c m hm
      ext z
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective (s := K) z
      exact ConcreteCategory.congr_hom hm x
  have bot (y : B) : g (s.leftSection y) = y :=
    ConcreteCategory.congr_hom s.leftSection_bottom y
  have top (y : B) : f (s.leftSection y) = s.rightSection (p y) :=
    ConcreteCategory.congr_hom s.leftSection_top y
  have eq (a b : B) (e : -a + b ∈ K) : p a = p b := by
    obtain ⟨x,hx⟩ := e
    change f.hom x - g.hom x = -a + b at hx
    have k (u : A) : p (f.hom u) = p (g.hom u) := ConcreteCategory.congr_hom s.condition u
    have add (u v : B) : p (u + v) = p (s.rightSection (p u) + s.rightSection (p v)) := by
      have z := k (s.leftSection u + s.leftSection v)
      rw [map_add f.hom, map_add g.hom, show f.hom (s.leftSection u) = _ from top u,
        show f.hom (s.leftSection v) = _ from top v, show g.hom (s.leftSection u) = _ from bot u,
        show g.hom (s.leftSection v) = _ from bot v] at z
      exact z.symm
    let y := a - g.hom x
    have l : a = y + g.hom x := (sub_add_cancel _ _).symm
    have r : b = y + f.hom x := by dsimp [y]; rw [sub_eq_iff_eq_add.mp hx]; abel
    rw [l,r,add,add y (f.hom x),k]
  let sec : Q → B := Quotient.lift (fun b => s.rightSection (p b))
    (fun a b e => congrArg s.rightSection (eq a b (QuotientAddGroup.eq.mp (Quotient.sound e))))
  have sp : IsSplitCoequalizer (G.map f) (G.map g) (G.map q) := {
    rightSection := TypeCat.ofHom sec
    leftSection := s.leftSection
    condition := by rw [← G.map_comp, ← G.map_comp, w]
    rightSection_π := by
      ext z
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective (s := K) z
      change q (s.rightSection (p y)) = q y
      rw [← top, ← show q (g (s.leftSection y)) = q y from congrArg q (bot y)]
      exact ConcreteCategory.congr_hom w _
    leftSection_bottom := s.leftSection_bottom
    leftSection_top := s.leftSection_top }
  exact preservesColimit_of_preserves_colimit_cocone col
    ((isColimitMapCoconeCoforkEquiv G w).symm sp.isCoequalizer)

theorem variety : (CategoryTheory.Monad.comparison AddCommGrpCat.adj.{0}).IsEquivalence := by
  have : CategoryTheory.Monad.HasCoequalizerOfIsSplitPair G := ⟨inferInstance⟩
  have : CategoryTheory.Monad.PreservesColimitOfIsSplitPair G := ⟨fun f g => preserves f g⟩
  exact (CategoryTheory.Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
    AddCommGrpCat.adj.{0}).eqv

theorem misses (B : E) (i : H.obj B ≅ of (ZMod 2)) : False := by
  have : HasUniqueDiv (H.obj B) := B.property
  have h : i.inv.hom 1 = i.inv.hom 0 := by
    apply nsmul_right_injective (show (2 : ℕ) ≠ 0 by decide)
    dsimp only
    rw [← map_nsmul, ← map_nsmul, show (2 : ℕ) • (1 : ZMod 2) = 2 • (0 : ZMod 2) by decide]
  have k : (1 : ZMod 2) = 0 := (ConcreteCategory.bijective_of_isIso i.inv).1 h
  exact one_ne_zero k

/-- cat.monads.false-composite.witness. The same monad misses the two-element group. -/
theorem witness :
    Nonempty (MonadicRightAdjoint H) ∧ Nonempty (MonadicRightAdjoint G) ∧
    restricted.toMonad = AddCommGrpCat.adj.toMonad ∧ ¬ Nonempty (MonadicRightAdjoint (H ⋙ G)) := by
  let := reflection
  have := variety
  refine ⟨⟨inferInstance⟩, ⟨⟨free, AddCommGrpCat.adj, variety⟩⟩, rfl, ?_⟩
  rintro ⟨inst⟩
  have : CategoryTheory.Monad.CreatesColimitOfIsSplitPair (H ⋙ G) :=
    ⟨fun f g => CategoryTheory.Monad.createsGSplitCoequalizersOfMonadic _ f g⟩
  have : (CategoryTheory.Monad.comparison restricted).IsEquivalence :=
    (CategoryTheory.Monad.monadicOfCreatesGSplitCoequalizers restricted).eqv
  let K := CategoryTheory.Monad.comparison AddCommGrpCat.adj.{0}
  let J := CategoryTheory.Monad.comparison restricted
  let Z := of (ZMod 2)
  let B := J.objPreimage (K.obj Z)
  have i : K.obj (H.obj B) ≅ K.obj Z := J.objObjPreimageIso (K.obj Z)
  exact misses B (K.preimageIso i)

end
end Arche.Lessons.Monads.FalseComposite
