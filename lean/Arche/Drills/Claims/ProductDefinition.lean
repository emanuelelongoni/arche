import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Basic.Real.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.PNat.Factors
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.Category.TopCat.Basic

set_option autoImplicit false

open CategoryTheory

universe u v w

namespace Arche.Drills.Claims.ProductDefinition

/-!
Certificates for the claims of `library/pages/cat.products.binary.mathematics.yaml`.

A product is defined as on the page, by its property (`IsProduct`). In Mathlib `f ≫ g` is `f` followed
by `g`, which the page writes `g ∘ f`. Where an arrow from `a` to `b` means that a relation holds, the
category is `Thin`: it has one arrow from `a` to `b` if `R a b` holds, and none if not.
-/

/-- `P` with the arrows `p` and `q` is a product of `X` and `Y`: for every `S` and all `a : S ⟶ X`,
`b : S ⟶ Y` there is exactly one `t : S ⟶ P` with `p ∘ t = a` and `q ∘ t = b`. -/
def IsProduct {C : Type u} [Category.{v} C] {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) : Prop :=
  ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y), ∃! t : S ⟶ P, t ≫ p = a ∧ t ≫ q = b

/-- The same for a family of factors. -/
def IsFamilyProduct {C : Type u} [Category.{v} C] {I : Type w} {X : I → C} {P : C}
    (p : ∀ i, P ⟶ X i) : Prop :=
  ∀ (S : C) (a : ∀ i, S ⟶ X i), ∃! t : S ⟶ P, ∀ i, t ≫ p i = a i

/-- The arrow `⟨a, b⟩` into a product. -/
noncomputable def IsProduct.pair {C : Type u} [Category.{v} C] {X Y P : C} {p : P ⟶ X} {q : P ⟶ Y}
    (h : IsProduct p q) {S : C} (a : S ⟶ X) (b : S ⟶ Y) : S ⟶ P := (h S a b).choose

/-- The elements of `A`, as the objects of a category in which an arrow from `a` to `b` means
`R a b`. -/
def Thin {A : Type u} (R : A → A → Prop) (_ : ∀ a, R a a) (_ : ∀ a b c, R a b → R b c → R a c) :
    Type u := A

instance {A : Type u} (R : A → A → Prop) (r : ∀ a, R a a) (t : ∀ a b c, R a b → R b c → R a c) :
    Category.{0} (Thin R r t) where
  Hom a b := PLift (R a b)
  id a := ⟨r a⟩
  comp f g := ⟨t _ _ _ f.down g.down⟩

/-- `P` is a product of `x` and `y`, with some projections, in the category `Thin R`. -/
def IsThinProduct {A : Type u} (R : A → A → Prop) (r : ∀ a, R a a)
    (t : ∀ a b c, R a b → R b c → R a c) (x y P : A) : Prop :=
  ∃ (p : @Quiver.Hom (Thin R r t) _ P x) (q : @Quiver.Hom (Thin R r t) _ P y), IsProduct p q

/-- In such a category a product of `x` and `y` is a `P` such that `s` has an arrow to `x` and one to
`y` exactly when it has one to `P`. -/
theorem isThinProduct_iff {A : Type u} (R : A → A → Prop) (r : ∀ a, R a a)
    (t : ∀ a b c, R a b → R b c → R a c) (x y P : A) :
    IsThinProduct R r t x y P ↔ ∀ s, R s x ∧ R s y ↔ R s P := by
  constructor
  · rintro ⟨p, q, h⟩ s
    exact ⟨fun ⟨a, b⟩ => (h s ⟨a⟩ ⟨b⟩).choose.down,
      fun c => ⟨t _ _ _ c p.down, t _ _ _ c q.down⟩⟩
  · intro h
    obtain ⟨p, q⟩ := (h P).2 (r P)
    exact ⟨⟨p⟩, ⟨q⟩, fun s a b => ⟨⟨(h s).1 ⟨a.down, b.down⟩⟩, ⟨rfl, rfl⟩, fun _ _ => rfl⟩⟩

/-- The claim `projections-come-free`. -/
theorem projections_come_free {C : Type u} [Category.{v} C] (X Y P : C)
    (Φ : ∀ S : C, (S ⟶ P) → (S ⟶ X) × (S ⟶ Y)) (bij : ∀ S, Function.Bijective (Φ S))
    (comp : ∀ (R S : C) (t : R ⟶ S) (f : S ⟶ P) (a : S ⟶ X) (b : S ⟶ Y),
      Φ S f = (a, b) → Φ R (t ≫ f) = (t ≫ a, t ≫ b)) :
    ∃ (p : P ⟶ X) (q : P ⟶ Y), (∀ (S : C) (f : S ⟶ P), Φ S f = (f ≫ p, f ≫ q)) ∧
      IsProduct p q := by
  have key : ∀ (S : C) (f : S ⟶ P), Φ S f = (f ≫ (Φ P (𝟙 P)).1, f ≫ (Φ P (𝟙 P)).2) := by
    intro S f
    have := comp S P f (𝟙 P) _ _ rfl
    rwa [Category.comp_id] at this
  refine ⟨_, _, key, fun S a b => ?_⟩
  obtain ⟨f, hf, one⟩ := (bij S).existsUnique (a, b)
  refine ⟨f, ?_, fun g hg => one g ?_⟩
  · rw [key] at hf
    exact Prod.ext_iff.1 hf
  · dsimp only
    rw [key]
    exact Prod.ext_iff.2 hg

/-- The claim `table`, one part for each row: the object named is a product with the evident
projections, and what the last column says. In the rows of numbers and subsets it is the only object
that is a product, and among statements the only one up to equivalence. -/
theorem table :
    -- sets, and maps
    (∀ X Y : Type u,
      IsProduct (C := Type u) (P := X × Y) (↾(Prod.fst : X × Y → X)) (↾(Prod.snd : X × Y → Y)) ∧
      ∀ S : Type u, Function.Bijective fun f : S → X × Y => (Prod.fst ∘ f, Prod.snd ∘ f)) ∧
    -- groups, and homomorphisms
    (∀ (G H : Type u) [Group G] [Group H],
      IsProduct (GrpCat.ofHom (MonoidHom.fst G H)) (GrpCat.ofHom (MonoidHom.snd G H)) ∧
      (∀ (g g' : G) (h h' : H), (g, h) * (g', h') = (g * g', h * h')) ∧
      ∀ (S : Type u) [Group S], Function.Bijective fun f : S →* G × H =>
        ((MonoidHom.fst G H).comp f, (MonoidHom.snd G H).comp f)) ∧
    -- spaces, and continuous maps
    (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y],
      IsProduct (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X)))
        (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y))) ∧
      (∀ W : Set (X × Y), IsOpen W ↔ ∃ B : Set (Set (X × Y)),
        (∀ b ∈ B, ∃ (U : Set X) (V : Set Y), IsOpen U ∧ IsOpen V ∧ b = U ×ˢ V) ∧ W = ⋃₀ B) ∧
      ∀ (S : Type u) [TopologicalSpace S] (f : S → X × Y),
        Continuous f ↔ Continuous (Prod.fst ∘ f) ∧ Continuous (Prod.snd ∘ f)) ∧
    -- positive whole numbers; `A` divides `B`
    (∀ x y : ℕ+,
      (∀ P, IsThinProduct (fun a b : ℕ+ => a ∣ b) dvd_refl (fun _ _ _ => dvd_trans) x y P ↔
        P = PNat.gcd x y) ∧
      ∀ s : ℕ+, s ∣ x ∧ s ∣ y ↔ s ∣ PNat.gcd x y) ∧
    -- real numbers; `A ≤ B`
    (∀ x y : ℝ,
      (∀ P, IsThinProduct (fun a b : ℝ => a ≤ b) le_refl (fun _ _ _ => le_trans) x y P ↔
        P = min x y) ∧
      ∀ s : ℝ, s ≤ x ∧ s ≤ y ↔ s ≤ min x y) ∧
    -- the subsets of a set; `A ⊆ B`
    (∀ (M : Type u) (X Y : Set M),
      (∀ P, IsThinProduct (fun A B : Set M => A ⊆ B) (fun _ => subset_rfl)
        (fun _ _ _ => Set.Subset.trans) X Y P ↔ P = X ∩ Y) ∧
      ∀ S : Set M, S ⊆ X ∧ S ⊆ Y ↔ S ⊆ X ∩ Y) ∧
    -- statements; `A` implies `B`
    (∀ X Y : Prop,
      (∀ P, IsThinProduct (fun A B : Prop => A → B) (fun _ => id)
        (fun _ _ _ f g => g ∘ f) X Y P ↔ (P ↔ X ∧ Y)) ∧
      ∀ S : Prop, (S → X) ∧ (S → Y) ↔ (S → X ∧ Y)) := by
  refine ⟨fun X Y => ⟨fun S a b => ?_, fun S => ⟨fun f g h => ?_, fun ab =>
      ⟨fun s => (ab.1 s, ab.2 s), rfl⟩⟩⟩,
    fun G H _ _ => ⟨fun S a b => ?_, fun _ _ _ _ => rfl, fun S _ => ⟨fun f g h => ?_, fun ab =>
      ⟨ab.1.prod ab.2, rfl⟩⟩⟩,
    fun X Y _ _ => ⟨fun S a b => ?_, fun W => ⟨fun hW => ?_, ?_⟩, fun S _ f => ?_⟩,
    fun x y => ?_, fun x y => ?_, fun M X Y => ?_, fun X Y => ?_⟩
  · refine ⟨↾fun s => (a s, b s), ⟨rfl, rfl⟩, ?_⟩
    rintro t ⟨rfl, rfl⟩
    rfl
  · funext s
    exact Prod.ext (congrFun (congrArg Prod.fst h) s) (congrFun (congrArg Prod.snd h) s)
  · refine ⟨GrpCat.ofHom (a.hom.prod b.hom), ⟨rfl, rfl⟩, ?_⟩
    rintro t ⟨rfl, rfl⟩
    rfl
  · ext s
    · exact DFunLike.congr_fun (congrArg Prod.fst h) s
    · exact DFunLike.congr_fun (congrArg Prod.snd h) s
  · refine ⟨TopCat.ofHom (a.hom.prodMk b.hom), ⟨rfl, rfl⟩, ?_⟩
    rintro t ⟨rfl, rfl⟩
    rfl
  · refine ⟨{b | b ⊆ W ∧ ∃ (U : Set X) (V : Set Y), IsOpen U ∧ IsOpen V ∧ b = U ×ˢ V},
      fun b hb => hb.2, ?_⟩
    apply Set.Subset.antisymm
    · rintro ⟨x, y⟩ hxy
      obtain ⟨U, V, hU, hV, hx, hy, hs⟩ := isOpen_prod_iff.1 hW x y hxy
      exact ⟨U ×ˢ V, ⟨hs, U, V, hU, hV, rfl⟩, hx, hy⟩
    · exact Set.sUnion_subset fun b hb => hb.1
  · rintro ⟨B, hB, rfl⟩
    refine isOpen_sUnion fun b hb => ?_
    obtain ⟨U, V, hU, hV, rfl⟩ := hB b hb
    exact hU.prod hV
  · exact continuous_prodMk (f := Prod.fst ∘ f) (g := Prod.snd ∘ f)
  · have key : ∀ s : ℕ+, s ∣ x ∧ s ∣ y ↔ s ∣ PNat.gcd x y := fun s =>
      ⟨fun h => PNat.dvd_gcd h.1 h.2, fun h =>
        ⟨h.trans (PNat.gcd_dvd_left x y), h.trans (PNat.gcd_dvd_right x y)⟩⟩
    refine ⟨fun P => ?_, key⟩
    rw [isThinProduct_iff]
    simp only [key]
    exact ⟨fun h => PNat.dvd_antisymm ((h P).2 dvd_rfl) ((h _).1 dvd_rfl), fun h s => by rw [h]⟩
  · refine ⟨fun P => ?_, fun s => le_min_iff.symm⟩
    rw [isThinProduct_iff]
    simp only [← le_min_iff]
    exact ⟨fun h => le_antisymm ((h P).2 le_rfl) ((h _).1 le_rfl), fun h s => by rw [h]⟩
  · refine ⟨fun P => ?_, fun s => Set.subset_inter_iff.symm⟩
    rw [isThinProduct_iff]
    simp only [← Set.subset_inter_iff]
    exact ⟨fun h => Set.Subset.antisymm ((h P).2 subset_rfl) ((h _).1 subset_rfl),
      fun h s => by rw [h]⟩
  · refine ⟨fun P => ?_, fun s => by tauto⟩
    rw [isThinProduct_iff]
    exact ⟨fun h => ⟨fun hp => ⟨((h P).2 id).1 hp, ((h P).2 id).2 hp⟩,
      (h (X ∧ Y)).1 ⟨And.left, And.right⟩⟩, fun h s => by rw [h]; tauto⟩

/-- The claim `two-moves`. The first part says that `⟨a, b⟩` is the arrow that the definition gives. -/
theorem two_moves {C : Type u} [Category.{v} C] {X Y P : C} {p : P ⟶ X} {q : P ⟶ Y}
    (h : IsProduct p q) :
    (∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y) (f : S ⟶ P),
      f = h.pair a b ↔ f ≫ p = a ∧ f ≫ q = b) ∧
    (∀ (S : C) (f g : S ⟶ P), f ≫ p = g ≫ p → f ≫ q = g ≫ q → f = g) ∧
    (∀ (R S : C) (t : R ⟶ S) (a : S ⟶ X) (b : S ⟶ Y),
      t ≫ h.pair a b = h.pair (t ≫ a) (t ≫ b)) ∧
    h.pair p q = 𝟙 P := by
  have spec : ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y), h.pair a b ≫ p = a ∧ h.pair a b ≫ q = b :=
    fun S a b => (h S a b).choose_spec.1
  have pair : ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y) (f : S ⟶ P),
      f = h.pair a b ↔ f ≫ p = a ∧ f ≫ q = b := fun S a b f =>
    ⟨fun e => e ▸ spec S a b, fun hf => (h S a b).unique hf (spec S a b)⟩
  refine ⟨pair, fun S f g h1 h2 => (h S _ _).unique ⟨h1, h2⟩ ⟨rfl, rfl⟩, fun R S t a b => ?_, ?_⟩
  · rw [pair, Category.assoc, Category.assoc, (spec S a b).1, (spec S a b).2]
    exact ⟨rfl, rfl⟩
  · exact ((pair _ _ _ _).2 ⟨Category.id_comp p, Category.id_comp q⟩).symm

/-- Every pair of parts comes from at least one arrow into `P`. -/
def AtLeastOne {C : Type u} [Category.{v} C] {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) : Prop :=
  ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y), ∃ t : S ⟶ P, t ≫ p = a ∧ t ≫ q = b

/-- Every pair of parts comes from at most one arrow into `P`. -/
def AtMostOne {C : Type u} [Category.{v} C] {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) : Prop :=
  ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y) (t t' : S ⟶ P),
    (t ≫ p = a ∧ t ≫ q = b) → (t' ≫ p = a ∧ t' ≫ q = b) → t = t'

/-- For sets the test with single elements is the definition. -/
theorem sets_by_elements {X Y P : Type u} (p : P → X) (q : P → Y) :
    (∀ x y, ∃! e, p e = x ∧ q e = y) ↔ IsProduct (C := Type u) (↾p) (↾q) := by
  constructor
  · intro h S a b
    choose e he one using h
    refine ⟨↾fun s => e (a s) (b s), ⟨?_, ?_⟩, ?_⟩
    · ext s; exact (he _ _).1
    · ext s; exact (he _ _).2
    · rintro t ⟨rfl, rfl⟩
      ext s
      exact one _ _ _ ⟨rfl, rfl⟩
  · intro h x y
    obtain ⟨t, ⟨h1, h2⟩, one⟩ := h PUnit (↾fun _ => x) (↾fun _ => y)
    refine ⟨t PUnit.unit, ⟨ConcreteCategory.congr_hom h1 PUnit.unit,
      ConcreteCategory.congr_hom h2 PUnit.unit⟩, fun e he => ?_⟩
    have := one (↾fun _ => e) ⟨by ext s; exact he.1, by ext s; exact he.2⟩
    exact ConcreteCategory.congr_hom this PUnit.unit

/-- For groups the test with single elements is the definition. -/
theorem groups_by_elements {X Y P : GrpCat.{u}} (p : P ⟶ X) (q : P ⟶ Y) :
    (∀ (x : X) (y : Y), ∃! e : P, p e = x ∧ q e = y) ↔ IsProduct p q := by
  have bij : (∀ (x : X) (y : Y), ∃! e : P, p e = x ∧ q e = y) ↔
      Function.Bijective (p.hom.prod q.hom) := by
    rw [Function.bijective_iff_existsUnique]
    simp only [Prod.forall, MonoidHom.prod_apply, Prod.mk.injEq]
  constructor
  · intro h S a b
    let e := MulEquiv.ofBijective _ (bij.1 h)
    have he : ∀ z, p.hom.prod q.hom (e.symm z) = z := e.apply_symm_apply
    refine ⟨GrpCat.ofHom (e.symm.toMonoidHom.comp (a.hom.prod b.hom)), ⟨?_, ?_⟩, fun t ht => ?_⟩
    · ext s; exact congrArg Prod.fst (he (a s, b s))
    · ext s; exact congrArg Prod.snd (he (a s, b s))
    · ext s
      apply (bij.1 h).1
      refine Eq.trans ?_ (he (a s, b s)).symm
      exact Prod.ext (ConcreteCategory.congr_hom ht.1 s) (ConcreteCategory.congr_hom ht.2 s)
  · intro h
    obtain ⟨t, ⟨h1, h2⟩, -⟩ := h (GrpCat.of (X × Y)) (GrpCat.ofHom (MonoidHom.fst X Y))
      (GrpCat.ofHom (MonoidHom.snd X Y))
    have r : t ≫ p = GrpCat.ofHom (MonoidHom.fst X Y) := h1
    have r' : t ≫ q = GrpCat.ofHom (MonoidHom.snd X Y) := h2
    have back : GrpCat.ofHom (p.hom.prod q.hom) ≫ t = 𝟙 P := by
      refine (h P p q).unique ⟨?_, ?_⟩ ⟨Category.id_comp p, Category.id_comp q⟩
      · rw [Category.assoc, r]; rfl
      · rw [Category.assoc, r']; rfl
    refine bij.2 ⟨fun d e hde => ?_, fun z => ⟨t z, ?_⟩⟩
    · have hd := ConcreteCategory.congr_hom back d
      have he := ConcreteCategory.congr_hom back e
      have : t (p.hom.prod q.hom d) = t (p.hom.prod q.hom e) := by rw [hde]
      exact hd.symm.trans (this.trans he)
    · have e1 := ConcreteCategory.congr_hom r z
      have e2 := ConcreteCategory.congr_hom r' z
      exact Prod.ext e1 e2

/-- The two colours. -/
inductive Colour
  | red
  | blue

/-- The claim `rivals`. The whole numbers are counted with and without the negative ones. -/
theorem rivals :
    -- the triples
    (∀ X Y : Type u,
      let p : X × Y × Colour → X := fun e => e.1
      let q : X × Y × Colour → Y := fun e => e.2.1
      AtLeastOne (C := Type u) (↾p) (↾q) ∧
        (Nonempty X → Nonempty Y → ¬ AtMostOne (C := Type u) (↾p) (↾q))) ∧
    -- a proper subset of the pairs
    (∀ (X Y : Type u) (D : Set (X × Y)), D ≠ Set.univ →
      let p : D → X := fun e => e.1.1
      let q : D → Y := fun e => e.1.2
      AtMostOne (C := Type u) (↾p) (↾q) ∧ ¬ AtLeastOne (C := Type u) (↾p) (↾q)) ∧
    -- the empty set
    (∀ (X Y P : Type u) [IsEmpty P] (p : P → X) (q : P → Y), Nonempty X → Nonempty Y →
      AtMostOne (C := Type u) (↾p) (↾q) ∧ ¬ AtLeastOne (C := Type u) (↾p) (↾q)) ∧
    -- single elements, for sets and for groups
    (∀ (X Y P : Type u) (p : P → X) (q : P → Y),
      (∀ x y, ∃! e, p e = x ∧ q e = y) ↔ IsProduct (C := Type u) (↾p) (↾q)) ∧
    (∀ (X Y P : GrpCat.{u}) (p : P ⟶ X) (q : P ⟶ Y),
      (∀ (x : X) (y : Y), ∃! e : P, p e = x ∧ q e = y) ↔ IsProduct p q) ∧
    -- as many whole numbers as pairs of them
    Nonempty (ℕ ≃ ℕ × ℕ) ∧ Nonempty (ℤ ≃ ℤ × ℤ) := by
  refine ⟨fun X Y => ⟨fun S a b => ⟨↾fun s => (a s, b s, Colour.red), rfl, rfl⟩, ?_⟩,
    fun X Y D hD => ⟨?_, fun h => ?_⟩, fun X Y P _ p q ⟨x⟩ ⟨y⟩ => ⟨?_, fun h => ?_⟩,
    fun X Y P p q => sets_by_elements p q, fun X Y P p q => groups_by_elements p q,
    ⟨(Denumerable.eqv (ℕ × ℕ)).symm⟩, ⟨Denumerable.equiv₂ ℤ (ℤ × ℤ)⟩⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    have := h PUnit (↾fun _ => x) (↾fun _ => y) (↾fun _ => (x, y, Colour.red))
      (↾fun _ => (x, y, Colour.blue)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    have := congrArg (fun e : X × Y × Colour => e.2.2) (ConcreteCategory.congr_hom this PUnit.unit)
    exact Colour.noConfusion this
  · rintro S a b t t' ⟨h1, h2⟩ ⟨h1', h2'⟩
    ext s
    · exact ConcreteCategory.congr_hom (h1.trans h1'.symm) s
    · exact ConcreteCategory.congr_hom (h2.trans h2'.symm) s
  · obtain ⟨⟨x, y⟩, hxy⟩ := (Set.ne_univ_iff_exists_notMem D).1 hD
    obtain ⟨t, h1, h2⟩ := h PUnit (↾fun _ => x) (↾fun _ => y)
    have e1 := ConcreteCategory.congr_hom h1 PUnit.unit
    have e2 := ConcreteCategory.congr_hom h2 PUnit.unit
    have e : (t PUnit.unit).1 = (x, y) := Prod.ext e1 e2
    exact hxy (e ▸ (t PUnit.unit).2)
  · intro S a b t t' _ _
    ext s
    exact isEmptyElim (t s : P)
  · obtain ⟨t, -⟩ := h PUnit (↾fun _ => x) (↾fun _ => y)
    exact isEmptyElim (t PUnit.unit : P)

/-- The claim `problems`. A product of no factors is a product of the family with no members; it is an
object that receives exactly one arrow from every object. -/
theorem problems :
    -- no factors, in any category
    (∀ (C : Type u) [Category.{v} C] (X : Empty → C) (P : C) (p : ∀ i, P ⟶ X i),
      IsFamilyProduct p ↔ ∀ S : C, ∃ t : S ⟶ P, ∀ t' : S ⟶ P, t' = t) ∧
    -- among sets
    (∀ (X : Empty → Type u) (P : Type u) (p : ∀ i, P ⟶ X i),
      IsFamilyProduct p ↔ Nat.card P = 1) ∧
    -- among the positive whole numbers under divisibility
    (∀ X : Empty → Thin (fun a b : ℕ+ => a ∣ b) dvd_refl (fun _ _ _ => dvd_trans),
      ¬ ∃ (P : Thin (fun a b : ℕ+ => a ∣ b) dvd_refl (fun _ _ _ => dvd_trans))
        (p : ∀ i, P ⟶ X i), IsFamilyProduct p) ∧
    -- with 0 admitted
    (∀ (X : Empty → Thin (fun a b : ℕ => a ∣ b) dvd_refl (fun _ _ _ => dvd_trans))
      (P : Thin (fun a b : ℕ => a ∣ b) dvd_refl (fun _ _ _ => dvd_trans))
      (p : ∀ i, P ⟶ X i), IsFamilyProduct p ↔ P = (0 : ℕ)) ∧
    -- two at a time
    (∀ (C : Type u) [Category.{v} C] (X Y Z P Q : C) (p : P ⟶ X) (q : P ⟶ Y) (r : Q ⟶ P)
      (s : Q ⟶ Z), IsProduct p q → IsProduct r s →
      ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y) (c : S ⟶ Z),
        ∃! t : S ⟶ Q, t ≫ (r ≫ p) = a ∧ t ≫ (r ≫ q) = b ∧ t ≫ s = c) := by
  have none : ∀ {C : Type u} [Category.{v} C] (X : Empty → C) (P : C) (p : ∀ i, P ⟶ X i),
      IsFamilyProduct p ↔ ∀ S : C, ∃ t : S ⟶ P, ∀ t' : S ⟶ P, t' = t := fun X P p =>
    ⟨fun h S => let ⟨t, _, one⟩ := h S (fun i => i.elim); ⟨t, fun t' => one t' fun i => i.elim⟩,
      fun h S a => let ⟨t, one⟩ := h S; ⟨t, fun i => i.elim, fun t' _ => one t'⟩⟩
  refine ⟨fun C _ => none, fun X P p => ?_, ?_, fun X P p => ⟨fun h => ?_, ?_⟩, ?_⟩
  · rw [Nat.card_eq_one_iff_unique]
    constructor
    · intro h
      obtain ⟨t, -, one⟩ := h PUnit (fun i => i.elim)
      refine ⟨⟨fun d e => ?_⟩, ⟨t PUnit.unit⟩⟩
      have hd := one (↾fun _ => d) fun i => i.elim
      have he := one (↾fun _ => e) fun i => i.elim
      exact ConcreteCategory.congr_hom (hd.trans he.symm) PUnit.unit
    · rintro ⟨_, ⟨e⟩⟩ S a
      exact ⟨↾fun _ => e, fun i => i.elim, fun t _ => by ext s; exact Subsingleton.elim _ _⟩
  · rintro X ⟨P, p, h⟩
    let P' : ℕ+ := P
    obtain ⟨⟨t⟩, -⟩ := h (P' + 1 : ℕ+) (fun i => i.elim)
    have := PNat.le_of_dvd (m := P' + 1) (n := P') t
    exact absurd (PNat.lt_add_one_iff.2 le_rfl) (not_lt.2 this)
  · obtain ⟨⟨t⟩, -⟩ := h (0 : ℕ) (fun i => i.elim)
    exact Nat.eq_zero_of_zero_dvd t
  · rintro rfl S a
    exact ⟨⟨dvd_zero (α := ℕ) S⟩, fun i => i.elim, fun _ _ => rfl⟩
  · intro C _ X Y Z P Q p q r s hP hQ S a b c
    obtain ⟨f, ⟨h1, h2⟩, onef⟩ := hP S a b
    obtain ⟨t, ⟨h3, h4⟩, onet⟩ := hQ S f c
    refine ⟨t, ⟨?_, ?_, h4⟩, ?_⟩
    · rw [← Category.assoc, h3, h1]
    · rw [← Category.assoc, h3, h2]
    · rintro t' ⟨e1, e2, e3⟩
      exact onet t' ⟨onef _ ⟨by rw [Category.assoc, e1], by rw [Category.assoc, e2]⟩, e3⟩

end Arche.Drills.Claims.ProductDefinition
