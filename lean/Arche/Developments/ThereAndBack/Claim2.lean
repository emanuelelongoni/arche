import Arche.Developments.ThereAndBack.Claim1
import Arche.Lessons.Category.ConcreteCategories
import Mathlib.CategoryTheory.Iso
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.Defs

set_option autoImplicit false

namespace Arche.Developments.ThereAndBack.Claim2

open CategoryTheory Arche.Lessons.Category.ConcreteCategories

universe u v

/-!
Certificate for the claim `m2` of `dev.cat.iso.concrete.there-and-back`, the quoted sentence on
relations and operations. The first part, categories of sets with structure and allowed maps, is used
by the drills.
-/

/-! ### Sets with structure and allowed maps -/

section Concrete

variable {Ob : Type u} {U : Ob → Type v} {Adm : ∀ A B : Ob, (U A → U B) → Prop}

/-- The objects of the category of a choice of allowed maps. `U A` is the set of the object `A`, and
`Adm A B f` says that the map `f` is allowed. `IsConcrete` says that identities are allowed, and
composites of allowed maps. -/
structure Obj (_K : IsConcrete U Adm) where
  ob : Ob

/-- An arrow from `A` to `B` is an allowed map. -/
instance (K : IsConcrete U Adm) : Category.{v} (Obj K) where
  Hom A B := Arrow Adm A.ob B.ob
  id A := ⟨fun x => x, K.one A.ob⟩
  comp f g := ⟨g.fn ∘ f.fn, K.comp _ _ _ f.fn g.fn f.adm g.adm⟩

/-- The arrow of an allowed map. -/
def arrow {K : IsConcrete U Adm} {A B : Obj K} (f : U A.ob → U B.ob) (h : Adm A.ob B.ob f) : A ⟶ B :=
  ⟨f, h⟩

variable {K : IsConcrete U Adm} {A B : Obj K}

/-- Two arrows undo each other exactly when their maps do. -/
theorem undo_iff (f : A ⟶ B) (g : B ⟶ A) :
    (f ≫ g = 𝟙 A ∧ g ≫ f = 𝟙 B) ↔
      Function.LeftInverse g.fn f.fn ∧ Function.RightInverse g.fn f.fn :=
  ⟨fun h => ⟨fun x => congrFun (congrArg Arrow.fn h.1) x,
      fun x => congrFun (congrArg Arrow.fn h.2) x⟩,
    fun h => ⟨Arrow.eq h.1, Arrow.eq h.2⟩⟩

/-- An allowed map is an isomorphism exactly when it has an inverse map that is allowed. -/
theorem isIso_iff (f : A ⟶ B) : IsIso f ↔ ∃ g : U B.ob → U A.ob,
    Function.LeftInverse g f.fn ∧ Function.RightInverse g f.fn ∧ Adm B.ob A.ob g := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.fn, ((undo_iff f g).1 hg).1, ((undo_iff f g).1 hg).2, g.adm⟩
  · rintro ⟨g, h1, h2, ad⟩
    exact ⟨arrow g ad, (undo_iff f _).2 ⟨h1, h2⟩⟩

/-- An isomorphism is a bijection. -/
theorem bijective (f : A ⟶ B) (h : IsIso f) : Function.Bijective f.fn :=
  let ⟨_, h1, h2, _⟩ := (isIso_iff f).1 h
  ⟨h1.injective, h2.surjective⟩

/-- If the inverse of an allowed bijection is always allowed, every bijection is an isomorphism. -/
theorem isIso_iff_bijective (f : A ⟶ B)
    (h : ∀ g : U B.ob → U A.ob, Function.LeftInverse g f.fn → Function.RightInverse g f.fn →
      Adm B.ob A.ob g) : IsIso f ↔ Function.Bijective f.fn := by
  refine ⟨bijective f, fun hf => (isIso_iff f).2 ?_⟩
  obtain ⟨g, h1, h2⟩ := Function.bijective_iff_has_inverse.1 hf
  exact ⟨g, h1, h2, h g h1 h2⟩

/-- Two objects are isomorphic exactly when there are allowed maps both ways that undo each other. -/
theorem isomorphic_iff (A B : Obj K) : Nonempty (A ≅ B) ↔
    ∃ (f : U A.ob → U B.ob) (g : U B.ob → U A.ob), Adm A.ob B.ob f ∧ Adm B.ob A.ob g ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f := by
  constructor
  · rintro ⟨e⟩
    have := (undo_iff e.hom e.inv).1 ⟨e.hom_inv_id, e.inv_hom_id⟩
    exact ⟨e.hom.fn, e.inv.fn, e.hom.adm, e.inv.adm, this.1, this.2⟩
  · rintro ⟨f, g, hf, hg, h1, h2⟩
    have := (undo_iff (arrow f hf : A ⟶ B) (arrow g hg)).2 ⟨h1, h2⟩
    exact ⟨⟨arrow f hf, arrow g hg, this.1, this.2⟩⟩

end Concrete

/-! ### Operations -/

/-- A family of operations on `A`: for every index `i` an operation that takes `n i` elements. -/
abbrev Operations (I : Type*) (n : I → ℕ) (A : Type*) : Type _ := ∀ i, (Fin (n i) → A) → A

section Operations

variable {I : Type*} {n : I → ℕ} {A B : Type*}

/-- `f` respects the operations: `f(o(a₁, …, aₙ)) = o(f(a₁), …, f(aₙ))` for each of them. -/
def Respects (o : Operations I n A) (o' : Operations I n B) (f : A → B) : Prop :=
  ∀ i a, f (o i a) = o' i (f ∘ a)

/-- No result is new: the one of `a₁, …, aₙ` was already there, and there is no room for another. -/
theorem no_new_result {o : Operations I n A} {o' : Operations I n B} {f : A → B}
    (hf : Function.Injective f) (h : Respects o o' f) {i : I} {a : Fin (n i) → A} {c : A}
    (hc : o' i (f ∘ a) = f c) : o i a = c :=
  hf ((h i a).trans hc)

/-- So the way back respects the operations. -/
theorem respects_back {o : Operations I n A} {o' : Operations I n B} {f : A → B} {g : B → A}
    (h : Respects o o' f) (h1 : Function.LeftInverse g f) (h2 : Function.RightInverse g f) :
    Respects o' o g := by
  intro i b
  refine (no_new_result h1.injective h ?_).symm
  rw [h2, ← Function.comp_assoc, h2.comp_eq_id, Function.id_comp]

end Operations

/-- The claim `m2`. -/
theorem certificate :
    -- operations of any finite arities: results are reflected, and the inverse respects them
    (∀ (I : Type*) (n : I → ℕ) (A B : Type*) (o : Operations I n A) (o' : Operations I n B)
      (f : A → B), Respects o o' f →
      (Function.Injective f → ∀ (i : I) (a : Fin (n i) → A) (c : A),
        o' i (fun k => f (a k)) = f c → o i a = c) ∧
      (∀ g : B → A, Function.LeftInverse g f → Function.RightInverse g f → Respects o' o g)) ∧
    -- monoids
    (∀ (M N : Type*) [Monoid M] [Monoid N] (f : M →* N), Function.Bijective f →
      ∃ g : N →* M, Function.LeftInverse g f ∧ Function.RightInverse g f) ∧
    -- rings
    (∀ (R S : Type*) [Ring R] [Ring S] (f : R →+* S), Function.Bijective f →
      ∃ g : S →+* R, Function.LeftInverse g f ∧ Function.RightInverse g f) ∧
    -- vector spaces over a field
    (∀ (k V W : Type*) [Field k] [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
      (f : V →ₗ[k] W), Function.Bijective f →
      ∃ g : W →ₗ[k] V, Function.LeftInverse g f ∧ Function.RightInverse g f) ∧
    -- relations: a bijection that keeps an order, whose inverse does not
    (∃ (P Q : Type) (_ : PartialOrder P) (_ : PartialOrder Q) (f : P → Q) (g : Q → P),
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧ (∀ x y, x ≤ y → f x ≤ f y) ∧
      ¬ ∀ u v, u ≤ v → g u ≤ g v) := by
  refine ⟨fun I n A B o o' f h => ⟨fun hf i a c hc => no_new_result hf h hc,
    fun g h1 h2 => respects_back h h1 h2⟩, ?_, ?_, ?_, ?_⟩
  · intro M N _ _ f hf
    obtain ⟨g, h1, h2⟩ := Function.bijective_iff_has_inverse.1 hf
    exact ⟨⟨⟨g, hf.1 (by rw [h2, map_one])⟩, fun x y => hf.1 (by
      change f (g (x * y)) = f (g x * g y)
      rw [map_mul, h2, h2, h2])⟩, h1, h2⟩
  · intro R S _ _ f hf
    obtain ⟨g, h1, h2⟩ := Function.bijective_iff_has_inverse.1 hf
    exact ⟨{ toFun := g
             map_one' := hf.1 (by rw [h2, map_one])
             map_mul' := fun x y => hf.1 (by rw [map_mul, h2, h2, h2])
             map_zero' := hf.1 (by rw [h2, map_zero])
             map_add' := fun x y => hf.1 (by rw [map_add, h2, h2, h2]) }, h1, h2⟩
  · intro k V W _ _ _ _ _ f hf
    obtain ⟨g, h1, h2⟩ := Function.bijective_iff_has_inverse.1 hf
    exact ⟨{ toFun := g
             map_add' := fun x y => hf.1 (by rw [map_add, h2, h2, h2])
             map_smul' := fun a x => hf.1 (by rw [map_smul, h2, h2, RingHom.id_apply]) }, h1, h2⟩
  · exact ⟨Claim1.Div 6, Claim1.Div 8, inferInstance, inferInstance, Claim1.toEight,
      Claim1.fromEight, Claim1.back.1, Claim1.back.2, fun _ _ h => Claim1.toEight_monotone h,
      fun h => Claim1.no_way_back _ Claim1.back.1 fun _ _ k => h _ _ k⟩

end Arche.Developments.ThereAndBack.Claim2
