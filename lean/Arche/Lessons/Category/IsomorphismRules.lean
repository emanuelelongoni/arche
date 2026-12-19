import Arche.Lessons.Category.Universal
import Arche.Lessons.Category.Cancellation
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Certificates for the atoms of ticket 476. In Lean, `f ≫ g` is the prose `g ∘ f`.
`Inverse f g` holds the two equations that make `g` an inverse of `f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.IsomorphismRules

open CategoryTheory

universe u v w t

/-! ### The composite of two homomorphisms -/

/-- x.cat.arrows.composite-homomorphism.solution, steps 1 and 2 (inner, outer). -/
theorem compositeHomomorphism {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]
    (f : G → H) (g : H → K) (hf : ∀ a b, f (a * b) = f a * f b)
    (hg : ∀ a b, g (a * b) = g a * g b) (a b : G) :
    (g ∘ f) (a * b) = (g ∘ f) a * (g ∘ f) b := by
  have inner : g (f (a * b)) = g (f a * f b) := congrArg g (hf a b)
  have outer : g (f a * f b) = g (f a) * g (f b) := hg (f a) (f b)
  exact inner.trans outer

section Rules
variable {C : Type u} [Category.{v} C]

/-- cat.cancel.section: `g` is a left and a right inverse of `f`. -/
def Inverse {A B : C} (f : A ⟶ B) (g : B ⟶ A) : Prop := f ≫ g = 𝟙 A ∧ g ≫ f = 𝟙 B

/-- An isomorphism in Mathlib's sense is an arrow with such an inverse. -/
theorem isIso_iff {A B : C} (f : A ⟶ B) : IsIso f ↔ ∃ g, Inverse f g :=
  ⟨fun h => h.out, fun h => ⟨h⟩⟩

/-! ### Identities -/

/-- cat.iso.identity-unique.proof, step 1 (one). Evaluate `i ∘ 1_A` in two ways. -/
theorem oneIdentity {A : C} (i : A ⟶ A) :
    ((∀ (X : C) (f : X ⟶ A), f ≫ i = f) → i = 𝟙 A) ∧
    ((∀ (Y : C) (g : A ⟶ Y), i ≫ g = g) → i = 𝟙 A) := by
  constructor
  · intro h
    have first : 𝟙 A ≫ i = 𝟙 A := h A (𝟙 A)
    have second : 𝟙 A ≫ i = i := Category.id_comp i
    exact second.symm.trans first
  · intro h
    have first : i ≫ 𝟙 A = 𝟙 A := h A (𝟙 A)
    have second : i ≫ 𝟙 A = i := Category.comp_id i
    exact second.symm.trans first

/-- An arrow together with its source and its target. -/
@[ext] structure Arr (C : Type u) [Category.{v} C] : Type (max u v) where
  src : C
  tar : C
  hom : src ⟶ tar

/-- The identity arrow of `A`, with its ends. -/
def Arr.one (A : C) : Arr C := ⟨A, A, 𝟙 A⟩

/-- cat.iso.identity-unique.proof, step 2 (different). Compare the sources. -/
theorem differentIdentities {A B : C} (h : Arr.one A = Arr.one B) : A = B :=
  congrArg Arr.src h

/-- cat.iso.identity-unique, both clauses and the closing sentence. -/
theorem identityUnique :
    (∀ (A : C) (i : A ⟶ A), ((∀ (X : C) (f : X ⟶ A), f ≫ i = f) → i = 𝟙 A) ∧
      ((∀ (Y : C) (g : A ⟶ Y), i ≫ g = g) → i = 𝟙 A)) ∧
    (∀ A B : C, A ≠ B → Arr.one A ≠ Arr.one B) ∧
    Function.Bijective (fun A : C =>
      (⟨Arr.one A, A, rfl⟩ : {e : Arr C // ∃ A, e = Arr.one A})) :=
  ⟨fun _ i => oneIdentity i, fun _ _ ne h => ne (differentIdentities h),
    fun _ _ h => differentIdentities (congrArg Subtype.val h),
    fun ⟨_, A, h⟩ => ⟨A, Subtype.ext h.symm⟩⟩

/-! ### Inverses -/

/-- cat.iso.inverse-unique.proof, step 1 (agree). Put `f` between its one-sided inverses. -/
theorem inversesAgree {A B : C} {f : A ⟶ B} {l r : B ⟶ A}
    (left : f ≫ l = 𝟙 A) (right : r ≫ f = 𝟙 B) : l = r := by
  have chain : r = l := by
    calc
      r = r ≫ 𝟙 A := (Category.comp_id r).symm
      _ = r ≫ (f ≫ l) := congrArg (r ≫ ·) left.symm
      _ = (r ≫ f) ≫ l := (Category.assoc r f l).symm
      _ = 𝟙 B ≫ l := congrArg (· ≫ l) right
      _ = l := Category.id_comp l
  exact chain.symm

/-- cat.iso.inverse-unique.proof, steps 1–3. -/
theorem inverseUnique {A B : C} (f : A ⟶ B) :
    (∀ l r : B ⟶ A, f ≫ l = 𝟙 A → r ≫ f = 𝟙 B →
      l = r ∧ Inverse f l ∧ IsIso f ∧
      (∀ l', f ≫ l' = 𝟙 A → l' = l) ∧ (∀ r', r' ≫ f = 𝟙 B → r' = l)) ∧
    (IsIso f → ∃! g, Inverse f g) := by
  have only : ∀ l r : B ⟶ A, f ≫ l = 𝟙 A → r ≫ f = 𝟙 B →
      (∀ l', f ≫ l' = 𝟙 A → l' = l) ∧ (∀ r', r' ≫ f = 𝟙 B → r' = l) := by
    intro l r left right
    exact ⟨fun l' h => (inversesAgree h right).trans (inversesAgree left right).symm,
      fun r' h => (inversesAgree left h).symm⟩
  constructor
  · intro l r left right
    have agree := inversesAgree left right
    have two : Inverse f l := ⟨left, agree ▸ right⟩
    exact ⟨agree, two, (isIso_iff f).mpr ⟨l, two⟩, only l r left right⟩
  · intro iso
    obtain ⟨g, hg⟩ := (isIso_iff f).mp iso
    exact ⟨g, hg, fun g' hg' => (only g g hg.1 hg.2).1 g' hg'.1⟩

/-! ### How isomorphisms combine -/

/-- cat.iso.closure.proof, step 1 (identity). -/
theorem identityInverse (A : C) : Inverse (𝟙 A) (𝟙 A) :=
  ⟨Category.id_comp _, Category.id_comp _⟩

/-- cat.iso.closure.proof, step 2 (inverse). Read the two equations from the other side. -/
theorem inverseInverse {A B : C} {f : A ⟶ B} {g : B ⟶ A} (h : Inverse f g) : Inverse g f :=
  ⟨h.2, h.1⟩

/-- A known pair in the middle of four arrows disappears. -/
theorem middle {A B D X : C} (a : A ⟶ B) (b : B ⟶ X) (c : X ⟶ B) (d : B ⟶ D)
    (known : b ≫ c = 𝟙 B) : (a ≫ b) ≫ (c ≫ d) = a ≫ d := by
  calc
    (a ≫ b) ≫ (c ≫ d) = a ≫ ((b ≫ c) ≫ d) := by simp only [Category.assoc]
    _ = a ≫ (𝟙 B ≫ d) := by rw [known]
    _ = a ≫ d := by rw [Category.id_comp]

/-- cat.iso.closure.proof, step 3 (composite). The inner pair cancels first. -/
theorem compositeInverse {A B D : C} {f : A ⟶ B} {f' : B ⟶ A} {g : B ⟶ D} {g' : D ⟶ B}
    (hf : Inverse f f') (hg : Inverse g g') : Inverse (f ≫ g) (g' ≫ f') :=
  ⟨(middle f g g' f' hg.1).trans hf.1, (middle g' f' f g hf.2).trans hg.2⟩

/-- cat.iso.closure, its three clauses. The inverses are named, and `inverseUnique` says that each
is the inverse. -/
theorem closure :
    (∀ A : C, IsIso (𝟙 A) ∧ ∀ i, Inverse (𝟙 A) i → i = 𝟙 A) ∧
    (∀ {A B : C} (f : A ⟶ B) (f' : B ⟶ A), Inverse f f' →
      IsIso f' ∧ ∀ i, Inverse f' i → i = f) ∧
    (∀ {A B D : C} (f : A ⟶ B) (f' : B ⟶ A) (g : B ⟶ D) (g' : D ⟶ B),
      Inverse f f' → Inverse g g' →
      IsIso (f ≫ g) ∧ ∀ i, Inverse (f ≫ g) i → i = g' ≫ f') := by
  have named {X Y : C} {a : X ⟶ Y} {b : Y ⟶ X} (h : Inverse a b) :
      IsIso a ∧ ∀ i, Inverse a i → i = b :=
    ⟨(isIso_iff a).mpr ⟨b, h⟩, fun _ hi => (((inverseUnique a).1 b b h.1 h.2).2.2.2.1) _ hi.1⟩
  exact ⟨fun A => named (identityInverse A), fun _ _ h => named (inverseInverse h),
    fun _ _ _ _ hf hg => named (compositeInverse hf hg)⟩

/-- `A ≅ B` in the sense of cat.iso.isomorphic: some isomorphism exists. -/
theorem isomorphic_iff {A B : C} : Nonempty (A ≅ B) ↔ ∃ f : A ⟶ B, ∃ g, Inverse f g :=
  ⟨fun ⟨e⟩ => ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩, fun ⟨f, g, h⟩ => ⟨⟨f, g, h.1, h.2⟩⟩⟩

/-- cat.iso.equivalence-relation.proof, steps 1–3. -/
theorem equivalenceRelation (A B D : C) :
    Nonempty (A ≅ A) ∧ (Nonempty (A ≅ B) → Nonempty (B ≅ A)) ∧
    (Nonempty (A ≅ B) → Nonempty (B ≅ D) → Nonempty (A ≅ D)) := by
  simp only [isomorphic_iff]
  refine ⟨⟨𝟙 A, 𝟙 A, identityInverse A⟩, ?_, ?_⟩
  · rintro ⟨f, f', h⟩
    exact ⟨f', f, inverseInverse h⟩
  · rintro ⟨f, f', hf⟩ ⟨g, g', hg⟩
    exact ⟨f ≫ g, g' ≫ f', compositeInverse hf hg⟩

/-! ### Matching arrows -/

/-- cat.iso.hom-bijections.proof, step 1 (from). Both rules are named. -/
def arrowsFrom {A B : C} (j : A ⟶ B) (j' : B ⟶ A) (h : Inverse j j') (X : C) :
    (X ⟶ A) ≃ (X ⟶ B) where
  toFun f := f ≫ j
  invFun g := g ≫ j'
  left_inv f := by
    calc
      (f ≫ j) ≫ j' = f ≫ (j ≫ j') := Category.assoc _ _ _
      _ = f ≫ 𝟙 A := congrArg (f ≫ ·) h.1
      _ = f := Category.comp_id f
  right_inv g := by
    calc
      (g ≫ j') ≫ j = g ≫ (j' ≫ j) := Category.assoc _ _ _
      _ = g ≫ 𝟙 B := congrArg (g ≫ ·) h.2
      _ = g := Category.comp_id g

/-- cat.iso.hom-bijections.proof, step 2 (to). First go back along the inverse. -/
def arrowsTo {A B : C} (j : A ⟶ B) (j' : B ⟶ A) (h : Inverse j j') (X : C) :
    (A ⟶ X) ≃ (B ⟶ X) where
  toFun f := j' ≫ f
  invFun g := j ≫ g
  left_inv f := by
    calc
      j ≫ (j' ≫ f) = (j ≫ j') ≫ f := (Category.assoc _ _ _).symm
      _ = 𝟙 A ≫ f := congrArg (· ≫ f) h.1
      _ = f := Category.id_comp f
  right_inv g := by
    calc
      j' ≫ (j ≫ g) = (j' ≫ j) ≫ g := (Category.assoc _ _ _).symm
      _ = 𝟙 B ≫ g := congrArg (· ≫ g) h.2
      _ = g := Category.id_comp g

/-- cat.iso.hom-bijections, both clauses. -/
theorem homBijections {A B : C} (j : A ⟶ B) (j' : B ⟶ A) (h : Inverse j j') (X : C) :
    (Function.LeftInverse (fun g : X ⟶ B => g ≫ j') (fun f : X ⟶ A => f ≫ j) ∧
      Function.RightInverse (fun g : X ⟶ B => g ≫ j') (fun f : X ⟶ A => f ≫ j)) ∧
    (Function.LeftInverse (fun g : B ⟶ X => j ≫ g) (fun f : A ⟶ X => j' ≫ f) ∧
      Function.RightInverse (fun g : B ⟶ X => j ≫ g) (fun f : A ⟶ X => j' ≫ f)) :=
  ⟨⟨(arrowsFrom j j' h X).left_inv, (arrowsFrom j j' h X).right_inv⟩,
    (arrowsTo j j' h X).left_inv, (arrowsTo j j' h X).right_inv⟩

/-! ### One-sided inverses and idempotents -/

/-- cat.iso.one-sided-idempotent.proof, step 1 (collapse). -/
theorem idempotent {A B : C} (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 A) :
    (g ≫ f) ≫ (g ≫ f) = g ≫ f := middle g f g f h

/-- cat.iso.one-sided-idempotent.proof, both steps. The example is in the category of sets. -/
theorem oneSidedIdempotent :
    (∀ {A B : C} (f : A ⟶ B) (g : B ⟶ A), f ≫ g = 𝟙 A → (g ≫ f) ≫ (g ≫ f) = g ≫ f) ∧
    Cancellation.writer ≫ Cancellation.reader = 𝟙 ℤ ∧
    (∀ x y : ℤ, (Cancellation.reader ≫ Cancellation.writer) (x, y) = (y - x, 2 * (y - x))) ∧
    (Cancellation.reader ≫ Cancellation.writer) (4, 7) = (3, 6) ∧
    (Cancellation.reader ≫ Cancellation.writer) (3, 6) = (3, 6) ∧
    Cancellation.reader ≫ Cancellation.writer ≠ 𝟙 (ℤ × ℤ) :=
  ⟨fun f g h => idempotent f g h, Cancellation.slips.1, fun _ _ => rfl, rfl, rfl,
    Cancellation.slips.2.2.2.2⟩

/-- x.cat.iso.composites-and-one-sided-inverses.solution, parts (a) and (b). -/
theorem compositesAndOneSided :
    (∀ {A B D : C} (f : A ⟶ B) (f' : B ⟶ A) (g : B ⟶ D) (g' : D ⟶ B),
      Inverse f f' → Inverse g g' → IsIso (f ≫ g) ∧ Inverse (f ≫ g) (g' ≫ f')) ∧
    (∀ {A B : C} (f : A ⟶ B) (g : B ⟶ A), f ≫ g = 𝟙 A → (g ≫ f) ≫ (g ≫ f) = g ≫ f) :=
  ⟨fun _ _ _ _ hf hg =>
    ⟨(isIso_iff _).mpr ⟨_, compositeInverse hf hg⟩, compositeInverse hf hg⟩,
    fun f g h => idempotent f g h⟩

end Rules

/-! ### Categories whose arrows are functions -/

/-- cat.iso.category-of-functions. -/
structure Functions (C : Type u) [Category.{v} C] where
  /-- The underlying set of an object. -/
  carrier : C → Type w
  /-- The underlying function of an arrow. -/
  fn : ∀ {A B : C}, (A ⟶ B) → carrier A → carrier B
  ext : ∀ {A B : C} (f g : A ⟶ B), (∀ x, fn f x = fn g x) → f = g
  one : ∀ (A : C) (x : carrier A), fn (𝟙 A) x = x
  comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : carrier A), fn (f ≫ g) x = fn g (fn f x)

/-- Mathlib's concrete categories are examples. -/
@[reducible] def ofConcrete (C : Type u) [Category.{v} C] {FC : C → C → Type t} {CC : C → Type w}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] : Functions.{u, v, w} C where
  carrier := CC
  fn f x := f x
  ext f g h := ConcreteCategory.hom_ext f g h
  one _ x := ConcreteCategory.id_apply x
  comp f g x := ConcreteCategory.comp_apply f g x

/-- cat.iso.concrete.proof, step 1 (criterion). -/
theorem criterion {C : Type u} [Category.{v} C] (F : Functions.{u, v, w} C) {A B : C}
    (f : A ⟶ B) :
    (∀ g, Inverse f g ↔ Function.LeftInverse (F.fn g) (F.fn f) ∧
      Function.RightInverse (F.fn g) (F.fn f)) ∧
    (IsIso f ↔ Function.Bijective (F.fn f) ∧ ∃ g : B ⟶ A,
      Function.LeftInverse (F.fn g) (F.fn f) ∧ Function.RightInverse (F.fn g) (F.fn f)) := by
  have key : ∀ g, Inverse f g ↔ Function.LeftInverse (F.fn g) (F.fn f) ∧
      Function.RightInverse (F.fn g) (F.fn f) := by
    intro g
    constructor
    · intro h
      constructor
      · intro x
        rw [← F.comp, h.1, F.one]
      · intro y
        rw [← F.comp, h.2, F.one]
    · rintro ⟨back, out⟩
      constructor
      · apply F.ext
        intro x
        rw [F.comp, F.one, back x]
      · apply F.ext
        intro y
        rw [F.comp, F.one, out y]
  refine ⟨key, ?_⟩
  rw [isIso_iff]
  constructor
  · rintro ⟨g, hg⟩
    have both := (key g).mp hg
    exact ⟨⟨both.1.injective, both.2.surjective⟩, g, both⟩
  · rintro ⟨_, g, both⟩
    exact ⟨g, (key g).mpr both⟩

/-- The inverse function of a bijection, with its two equations. -/
theorem inverseFunction {X : Type u} {Y : Type v} {f : X → Y} (h : Function.Bijective f) :
    ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  choose g out using h.2
  exact ⟨g, fun x => h.1 (out (f x)), out⟩

/-- cat.iso.concrete.proof, step 2 (sets). -/
theorem isoSets {A B : Type u} (f : A ⟶ B) : IsIso f ↔ Function.Bijective f := by
  rw [(criterion (ofConcrete (Type u)) f).2]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨g, both⟩ := inverseFunction h
  exact ⟨TypeCat.ofHom g, both⟩

/-- cat.iso.concrete.proof, step 3 (algebra), groups. -/
theorem isoGroups {A B : GrpCat.{u}} (f : A ⟶ B) : IsIso f ↔ Function.Bijective f := by
  rw [(criterion (ofConcrete GrpCat.{u}) f).2]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨g, back, out⟩ := inverseFunction h
  have mul : ∀ x y, g (x * y) = g x * g y :=
    RoundTrips.inverseRule f g (fun a b => map_mul f.hom a b) back out
  exact ⟨GrpCat.ofHom (MonoidHom.mk' g mul), back, out⟩

/-- cat.iso.concrete.proof, step 3 (algebra), vector spaces. -/
theorem isoVectorSpaces {k : Type v} [Field k] {A B : ModuleCat.{u} k} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f := by
  rw [(criterion (ofConcrete (ModuleCat.{u} k)) f).2]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨g, back, out⟩ := inverseFunction h
  have combination (a b : k) (x y : B) : a • g x + b • g y = g (a • x + b • y) := by
    have linear : f (a • g x + b • g y) = a • x + b • y := by
      calc
        f (a • g x + b • g y) = a • f (g x) + b • f (g y) := by
          change f.hom _ = a • f.hom _ + b • f.hom _
          rw [map_add, map_smul, map_smul]
        _ = a • x + b • y := by rw [out x, out y]
    exact (back _).symm.trans (congrArg g linear)
  let l : B →ₗ[k] A :=
    { toFun := g
      map_add' := fun x y => by simpa using (combination 1 1 x y).symm
      map_smul' := fun a x => by simpa using (combination a 0 x 0).symm }
  exact ⟨ModuleCat.ofHom l, back, out⟩

/-- cat.iso.concrete.proof, step 4 (spaces). -/
theorem isoSpaces {A B : TopCat.{u}} (f : A ⟶ B) :
    IsIso f ↔ ∃ h : A ≃ₜ B, ∀ x, h x = f x := by
  rw [(criterion (ofConcrete TopCat.{u}) f).2]
  constructor
  · rintro ⟨_, g, back, out⟩
    exact ⟨⟨⟨f, g, back, out⟩, f.hom.continuous, g.hom.continuous⟩, fun _ => rfl⟩
  · rintro ⟨h, same⟩
    have e : (f : A → B) = h := funext fun x => (same x).symm
    refine ⟨(show Function.Bijective (f : A → B) from e ▸ h.bijective), TopCat.ofHom ⟨h.symm, h.symm.continuous⟩, ?_, ?_⟩
    · intro x
      change h.symm (f x) = x
      rw [← same x, h.symm_apply_apply]
    · intro y
      change f (h.symm y) = y
      rw [← same, h.apply_symm_apply]

/-- cat.iso.concrete, clauses 1–4. -/
theorem concrete :
    (∀ (C : Type u) [Category.{v} C] (F : Functions.{u, v, w} C) {A B : C} (f : A ⟶ B),
      (∀ g, Inverse f g ↔ Function.LeftInverse (F.fn g) (F.fn f) ∧
        Function.RightInverse (F.fn g) (F.fn f)) ∧
      (IsIso f ↔ Function.Bijective (F.fn f) ∧ ∃ g : B ⟶ A,
        Function.LeftInverse (F.fn g) (F.fn f) ∧ Function.RightInverse (F.fn g) (F.fn f))) ∧
    (∀ {A B : Type u} (f : A ⟶ B), IsIso f ↔ Function.Bijective f) ∧
    (∀ {A B : GrpCat.{u}} (f : A ⟶ B), IsIso f ↔ Function.Bijective f) ∧
    (∀ (k : Type v) [Field k] {A B : ModuleCat.{u} k} (f : A ⟶ B),
      IsIso f ↔ Function.Bijective f) ∧
    (∀ {A B : TopCat.{u}} (f : A ⟶ B), IsIso f ↔ ∃ h : A ≃ₜ B, ∀ x, h x = f x) :=
  ⟨fun _ _ F _ _ f => criterion F f, fun f => isoSets f, fun f => isoGroups f,
    fun _ _ _ _ f => isoVectorSpaces f, fun f => isoSpaces f⟩

/-! ### Isomorphic objects in three categories -/

/-- cat.iso.isomorphic-examples.proof, step 1 (sets). -/
theorem isomorphicSets (A B : Type u) :
    Nonempty (A ≅ B) ↔ ∃ f : A → B, Function.Bijective f := by
  rw [isomorphic_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, (isoSets f).mp ((isIso_iff f).mpr hf)⟩
  · rintro ⟨f, hf⟩
    exact ⟨TypeCat.ofHom f, (isIso_iff _).mp ((isoSets (TypeCat.ofHom f)).mpr hf)⟩

/-- The affine map that takes `a` to `c` and `b` to `d`. -/
noncomputable def affine (a b c d t : ℝ) : ℝ := c + (d - c) / (b - a) * (t - a)

theorem affineMaps {a b c d : ℝ} (ab : a < b) (cd : c < d) {t : ℝ} (h : t ∈ Set.Icc a b) :
    affine a b c d t ∈ Set.Icc c d := by
  have slope : 0 < (d - c) / (b - a) := div_pos (sub_pos.mpr cd) (sub_pos.mpr ab)
  have atEnd : affine a b c d b = d := by
    unfold affine
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ab.ne')]
    ring
  constructor
  · unfold affine
    nlinarith [mul_nonneg slope.le (sub_nonneg.mpr h.1)]
  · have shorter : t - a ≤ b - a := by linarith [h.2]
    refine le_trans ?_ atEnd.le
    unfold affine
    linarith [mul_le_mul_of_nonneg_left shorter slope.le]

theorem affineBack {a b c d : ℝ} (ab : a < b) (cd : c < d) (t : ℝ) :
    affine c d a b (affine a b c d t) = t := by
  unfold affine
  have h1 := sub_ne_zero.mpr ab.ne'
  have h2 := sub_ne_zero.mpr cd.ne'
  field_simp
  ring

/-- The map `h` of the statement, between the two intervals. -/
noncomputable def intervalMap {a b c d : ℝ} (ab : a < b) (cd : c < d) :
    TopCat.of (Set.Icc a b) ⟶ TopCat.of (Set.Icc c d) :=
  TopCat.ofHom ⟨fun t => ⟨affine a b c d t, affineMaps ab cd t.2⟩, by
    unfold affine
    fun_prop⟩

/-- cat.iso.isomorphic-examples.proof, step 2 (intervals). -/
theorem intervals :
    (∀ {a b c d : ℝ} (ab : a < b) (cd : c < d),
      Inverse (intervalMap ab cd) (intervalMap cd ab)) ∧
    (∀ {a c d : ℝ}, c < d →
      ¬ Nonempty (TopCat.of (Set.Icc a a) ≅ TopCat.of (Set.Icc c d))) := by
  constructor
  · intro a b c d ab cd
    rw [(criterion (ofConcrete TopCat.{0}) _).1]
    exact ⟨fun t => Subtype.ext (affineBack ab cd t), fun t => Subtype.ext (affineBack cd ab t)⟩
  · intro a c d cd iso
    obtain ⟨f, hf⟩ := isomorphic_iff.mp iso
    have bij := ((criterion (ofConcrete TopCat.{0}) f).2.mp ((isIso_iff f).mpr hf)).1
    obtain ⟨s, hs⟩ := bij.2 ⟨c, le_rfl, cd.le⟩
    obtain ⟨t, ht⟩ := bij.2 ⟨d, cd.le, le_rfl⟩
    have one : s = t := Subtype.ext
      ((le_antisymm s.2.2 s.2.1).trans (le_antisymm t.2.2 t.2.1).symm)
    have same := hs.symm.trans ((congrArg _ one).trans ht)
    exact cd.ne (congrArg Subtype.val same)

/-- The finite ordinals, with all functions between them. -/
structure Ordinal where
  size : ℕ

instance : Category Ordinal where
  Hom m n := Fin m.size → Fin n.size
  id _ := id
  comp f g := g ∘ f

/-- The arrows of this category are functions. -/
@[reducible] def ordinalFunctions : Functions Ordinal where
  carrier n := Fin n.size
  fn f := f
  ext _ _ h := funext h
  one _ _ := rfl
  comp _ _ _ := rfl

/-- cat.iso.isomorphic-examples.proof, step 3 (ordinals), after assuming `m < n`. -/
theorem noShorter {m n : ℕ} (g : Fin n → Fin m) (inj : Function.Injective g) : ¬ m < n := by
  intro lt
  -- Read g as a function from n to itself. Its values are less than m.
  let g' : Fin n → Fin n := fun i => ⟨g i, (g i).2.trans lt⟩
  have inj' : Function.Injective g' := fun i j h =>
    inj (Fin.ext (Fin.mk.inj h))
  have misses : ∀ i, g' i ≠ ⟨m, lt⟩ := fun i h => (g i).2.ne (congrArg Fin.val h)
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp inj') ⟨m, lt⟩
  exact misses i hi

/-- cat.iso.isomorphic-examples.proof, step 3 (ordinals). -/
theorem ordinalsSkeletal (m n : Ordinal) (iso : Nonempty (m ≅ n)) : m = n := by
  obtain ⟨f, g, hg⟩ := isomorphic_iff.mp iso
  have both := ((criterion ordinalFunctions f).1 g).mp hg
  have sizes : m.size = n.size := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact noShorter g both.2.injective lt
    · exact noShorter f both.1.injective gt
  cases m
  cases n
  exact congrArg Ordinal.mk sizes

/-- cat.iso.isomorphic-examples.proof, step 4 (swap). -/
theorem swap : ∃ f : (⟨2⟩ : Ordinal) ⟶ ⟨2⟩, IsIso f ∧ f ≠ 𝟙 _ ∧
    (f : Fin 2 → Fin 2) 0 = 1 ∧ (f : Fin 2 → Fin 2) 1 = 0 := by
  let s : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  have twice : s ∘ s = id := by
    funext i
    revert i
    decide
  refine ⟨s, (isIso_iff _).mpr ⟨s, twice, twice⟩, ?_, rfl, rfl⟩
  intro h
  exact (by decide : s 0 ≠ 0) (congrFun h 0)

/-- cat.iso.isomorphic-examples, clauses 1–3 and the closing remark. -/
theorem isomorphicExamples :
    (∀ A B : Type u, Nonempty (A ≅ B) ↔ ∃ f : A → B, Function.Bijective f) ∧
    (∀ {a b c d : ℝ} (ab : a < b) (cd : c < d),
      Inverse (intervalMap ab cd) (intervalMap cd ab) ∧
      ∀ t, (intervalMap ab cd t : ℝ) = c + (d - c) / (b - a) * (t - a)) ∧
    (∀ {a c d : ℝ}, c < d →
      ¬ Nonempty (TopCat.of (Set.Icc a a) ≅ TopCat.of (Set.Icc c d))) ∧
    (∀ m n : Ordinal, Nonempty (m ≅ n) → m = n) ∧
    (∃ f : (⟨2⟩ : Ordinal) ⟶ ⟨2⟩, IsIso f ∧ f ≠ 𝟙 _ ∧
      (f : Fin 2 → Fin 2) 0 = 1 ∧ (f : Fin 2 → Fin 2) 1 = 0) :=
  ⟨isomorphicSets, fun ab cd => ⟨intervals.1 ab cd, fun _ => rfl⟩, intervals.2,
    ordinalsSkeletal, swap⟩

end Arche.Lessons.Category.IsomorphismRules
