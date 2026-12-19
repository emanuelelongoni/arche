import Mathlib.CategoryTheory.Category.Basic

/-!
For cat.order.thin.proof, composition is in diagram order. K.comp f g means g ∘ f.
The object type P : Type u lies in an arbitrary universe. Arr r a b : Type always
lies in the lowest one. This models the prose size convention without interpreting
Smith's plurals.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Thin

open CategoryTheory

universe u w

/-- cat.order.thin.proof steps 1–5. Category data and laws on fixed arrows. -/
structure CatOn {P : Type u} (Hom : P → P → Type w) where
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

variable {P : Type u} {Hom : P → P → Type w} {r : P → P → Prop} {a b c : P}

/-- cat.order.thin.proof step 4. Package these laws as a Mathlib category. -/
@[reducible] def CatOn.toCategory (K : CatOn Hom) : Category.{w} P where
  Hom := Hom
  id := K.id
  comp := K.comp
  id_comp := K.id_comp
  comp_id := K.comp_id
  assoc := K.assoc

/-- cat.order.thin.proof step 5. Take the same fields from any Mathlib category. -/
def CatOn.ofCategory (C : Type u) [Category.{w} C] : CatOn (fun a b : C => a ⟶ b) where
  id := CategoryStruct.id
  comp := CategoryStruct.comp
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- cat.order.thin.proof steps 1–3. The indices record the pair of ends. -/
structure Arr {P : Type u} (r : P → P → Prop) (a b : P) : Type where
  holds : r a b

/-- cat.order.antisymmetry.proof step 2. Both inverse equations. -/
def IsInverse (K : CatOn Hom) {a b : P} (f : Hom a b) (g : Hom b a) : Prop :=
  K.comp f g = K.id a ∧ K.comp g f = K.id b

/-- cat.order.antisymmetry.proof steps 3–4. Exactly the designated identities. -/
inductive IsIdentity (K : CatOn Hom) : ∀ {a b : P}, Hom a b → Prop
  | refl (a : P) : IsIdentity K (K.id a)

/-- cat.order.antisymmetry.proof step 4. An arrow with a two-sided inverse. -/
def Isomorphic (K : CatOn Hom) (a b : P) : Prop :=
  ∃ (f : Hom a b) (g : Hom b a), IsInverse K f g

/-- cat.order.thin.proof step 1. Reflexivity supplies the diagonal. -/
def identity (hr : ∀ a, r a a) (a : P) : Arr r a a := ⟨hr a⟩

/-- cat.order.thin.proof step 2. Transitivity supplies the outer pair. -/
def composite (ht : ∀ a b c, r a b → r b c → r a c)
    (f : Arr r a b) (g : Arr r b c) : Arr r a c := ⟨ht a b c f.holds g.holds⟩

/-- cat.order.thin.proof step 3. The ends determine the arrow. -/
theorem ends (f g : Arr r a b) : f = g := by
  cases f
  cases g
  rfl

/-- cat.order.thin.proof step 4. Any operations of these types satisfy the laws. -/
theorem laws (i : ∀ a, Arr r a a) (c : ∀ {a b d}, Arr r a b → Arr r b d → Arr r a d) :
    (∀ a b (f : Arr r a b), c (i a) f = f ∧ c f (i b) = f) ∧
    (∀ a b d e (f : Arr r a b) (g : Arr r b d) (h : Arr r d e), c (c f g) h = c f (c g h)) :=
  ⟨fun _ _ _ => ⟨ends _ _, ends _ _⟩, fun _ _ _ _ _ _ _ => ends _ _⟩

/-- cat.order.thin.proof step 4. Apply the laws to steps 1 and 2. -/
def thinCat (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) : CatOn (Arr r) :=
  let L := laws (identity hr) (composite ht)
  { id := identity hr
    comp := composite ht
    id_comp := fun f => (L.1 _ _ f).1
    comp_id := fun f => (L.1 _ _ f).2
    assoc := L.2 _ _ _ _ }

/-- cat.order.thin.proof step 5. Only the operations are needed. -/
theorem converse (K : CatOn Hom) :
    (∀ a, Nonempty (Hom a a)) ∧
    (∀ a b c, Nonempty (Hom a b) → Nonempty (Hom b c) → Nonempty (Hom a c)) := by
  refine ⟨fun a => ⟨K.id a⟩, ?_⟩
  rintro a b c ⟨f⟩ ⟨g⟩
  exact ⟨K.comp f g⟩

/-- cat.order.thin.proof step 5. Read off the original relation. -/
theorem exists_arrow : Nonempty (Arr r a b) ↔ r a b :=
  ⟨fun ⟨f⟩ => f.holds, fun h => ⟨⟨h⟩⟩⟩

/-- cat.order.thin.proof step 6. All arrows inject into pairs of objects. -/
theorem pair_injective (r : P → P → Prop) :
    Function.Injective (fun x : Σ a b : P, Arr r a b => (x.1, x.2.1)) := by
  rintro ⟨a, b, f⟩ ⟨d, e, g⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  cases ends f g
  rfl

/-- cat.order.thin.proof steps 1–6. Construction, necessity, uniqueness and size. -/
theorem thin {P : Type u} (r : P → P → Prop) :
    (∀ (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c),
      ∃ K : CatOn (Arr r), (∀ a, K.id a = ⟨hr a⟩) ∧
        ∀ a b c (f : Arr r a b) (g : Arr r b c), K.comp f g = ⟨ht a b c f.holds g.holds⟩) ∧
    (Nonempty (CatOn (Arr r)) → (∀ a, r a a) ∧ ∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b (f g : Arr r a b), f = g) ∧
    Function.Injective (fun x : Σ a b : P, Arr r a b => (x.1, x.2.1)) := by
  refine ⟨fun hr ht => ⟨thinCat hr ht, fun _ => rfl, fun _ _ _ _ _ => rfl⟩,
    ?_, fun _ _ => ends, pair_injective r⟩
  rintro ⟨K⟩
  obtain ⟨refl, trans⟩ := converse K
  exact ⟨fun a => exists_arrow.mp (refl a), fun a b c f g =>
    exists_arrow.mp (trans a b c (exists_arrow.mpr f) (exists_arrow.mpr g))⟩

/-- cat.order.thin.proof steps 1–6 including the unrestricted converse in step 5. -/
theorem thin_and_converse {P : Type u} (r : P → P → Prop) :
    ((∀ (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c),
      ∃ K : CatOn (Arr r), (∀ a, K.id a = ⟨hr a⟩) ∧
        ∀ a b c (f : Arr r a b) (g : Arr r b c), K.comp f g = ⟨ht a b c f.holds g.holds⟩) ∧
    (Nonempty (CatOn (Arr r)) → (∀ a, r a a) ∧ ∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b (f g : Arr r a b), f = g) ∧
    Function.Injective (fun x : Σ a b : P, Arr r a b => (x.1, x.2.1))) ∧
    ∀ (C : Type u) (Hom : C → C → Type w), CatOn Hom →
      (∀ a, Nonempty (Hom a a)) ∧
      (∀ a b c, Nonempty (Hom a b) → Nonempty (Hom b c) → Nonempty (Hom a c)) :=
  ⟨thin r, fun _ _ => converse⟩

section

variable (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c)

/-- cat.order.antisymmetry.proof step 1. The return arrow alone suffices. -/
theorem back {f : Arr r a b} {g : Arr r b a} :
    IsInverse (thinCat hr ht) f g → r b a := fun _ => g.holds

/-- cat.order.antisymmetry.proof step 2. Compute both diagonal pairs. -/
theorem inverse (hab : r a b) (hba : r b a) :
    IsInverse (thinCat hr ht) ⟨hab⟩ ⟨hba⟩ :=
  ⟨rfl, rfl⟩

/-- cat.order.antisymmetry.proof steps 1–2. The criterion for each arrow. -/
theorem invertible_iff (f : Arr r a b) :
    (∃ g, IsInverse (thinCat hr ht) f g) ↔ r b a :=
  ⟨fun ⟨_, h⟩ => back hr ht h, fun h => ⟨⟨h⟩, inverse hr ht f.holds h⟩⟩

/-- cat.order.antisymmetry.proof step 3. Identify the ends before comparing arrows. -/
theorem only_identities : (∀ a b, r a b → r b a → a = b) →
    (∀ a b (f : Arr r a b), (∃ g, IsInverse (thinCat hr ht) f g) →
      IsIdentity (thinCat hr ht) f) := by
  rintro anti a b f ⟨g, h⟩
  have eq := anti a b f.holds (back hr ht h)
  subst b
  rw [ends f ((thinCat hr ht).id a)]
  exact .refl a

/-- cat.order.antisymmetry.proof step 4. Every identity in any category has equal ends. -/
theorem identity_ends {K : CatOn Hom} {f : Hom a b} (h : IsIdentity K f) : a = b := by
  cases h
  rfl

/-- cat.order.antisymmetry.proof step 4. Apply the identity condition to the isomorphism. -/
theorem equal_ends : (∀ a b (f : Arr r a b), (∃ g, IsInverse (thinCat hr ht) f g) →
      IsIdentity (thinCat hr ht) f) →
    (∀ a b, Isomorphic (thinCat hr ht) a b → a = b) := by
  rintro onlyId a b ⟨f, g, h⟩
  exact identity_ends (onlyId a b f ⟨g, h⟩)

/-- cat.order.antisymmetry.proof step 5. Mutual precedence gives isomorphic objects. -/
theorem antisymmetric : (∀ a b, Isomorphic (thinCat hr ht) a b → a = b) →
    (∀ a b, r a b → r b a → a = b) :=
  fun eq a b hab hba => eq a b ⟨⟨hab⟩, ⟨hba⟩, inverse hr ht hab hba⟩

end

/-- cat.order.antisymmetry.proof steps 1–5. Close the cycle of implications. -/
theorem antisymmetry {P : Type u} (r : P → P → Prop)
    (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) :
    (∀ a b (f : Arr r a b), (∃ g, IsInverse (thinCat hr ht) f g) ↔ r b a) ∧
    ((∀ a b, r a b → r b a → a = b) ↔
      (∀ a b (f : Arr r a b), (∃ g, IsInverse (thinCat hr ht) f g) →
      IsIdentity (thinCat hr ht) f)) ∧
    ((∀ a b (f : Arr r a b), (∃ g, IsInverse (thinCat hr ht) f g) →
      IsIdentity (thinCat hr ht) f) ↔
      (∀ a b, Isomorphic (thinCat hr ht) a b → a = b)) :=
  ⟨fun _ _ => invertible_iff hr ht,
    ⟨only_identities hr ht, fun h => antisymmetric hr ht (equal_ends hr ht h)⟩,
    ⟨equal_ends hr ht, fun h => only_identities hr ht (antisymmetric hr ht h)⟩⟩

/-- cat.order.antisymmetry.proof after step 5. Includes the empty case. -/
theorem at_most_one (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c)
    (small : ∀ a b : P, a = b) :
    (∀ a b, r a b → r b a → a = b) ∧
    (∀ a b (f : Arr r a b), (∃ g, IsInverse (thinCat hr ht) f g) →
      IsIdentity (thinCat hr ht) f) ∧
    (∀ a b, Isomorphic (thinCat hr ht) a b → a = b) :=
  let anti : (∀ a b, r a b → r b a → a = b) := fun a b _ _ => small a b
  let ids := only_identities hr ht anti
  ⟨anti, ids, equal_ends hr ht ids⟩

/-- cat.order.two-way.witness step 1. Every pair is related. -/
def always (_ _ : Bool) : Prop := True

/-- cat.order.two-way.witness steps 1–3. The four pairs and the nonidentity isomorphism. -/
theorem two_way :
    ∃ K : CatOn (Arr always), (∀ a, K.id a = ⟨trivial⟩) ∧
      (∀ a b c (f : Arr always a b) (g : Arr always b c), K.comp f g = ⟨trivial⟩) ∧
      always false true ∧ always true false ∧ false ≠ true ∧
      IsInverse K (⟨trivial⟩ : Arr always false true) (⟨trivial⟩ : Arr always true false) ∧
      ¬ IsIdentity K (⟨trivial⟩ : Arr always false true) := by
  let K := thinCat (r := always) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
  have ne : false ≠ true := by intro h; cases h
  exact ⟨K, fun _ => rfl, fun _ _ _ _ _ => rfl, trivial, trivial, ne,
    ⟨rfl, rfl⟩, fun h => ne (identity_ends h)⟩

/-- cat.order.two-way.witness steps 1–2. Specialize the proposed implication. -/
theorem claim_fails :
    ¬ ∀ (P : Type) (r : P → P → Prop) (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c)
      (K : CatOn (Arr r)), (∀ a, K.id a = ⟨hr a⟩) →
      (∀ a b c (f : Arr r a b) (g : Arr r b c), K.comp f g = ⟨ht a b c f.holds g.holds⟩) →
      ∀ a b, r a b → r b a → a = b := by
  intro claim
  obtain ⟨K, i, c, f, g, ne, _⟩ := two_way
  exact ne (claim Bool always (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    K i c false true f g)

/-- cat.order.two-way.witness steps 1–3. Exhibit the category and refute the claim. -/
theorem witness :
    (∃ K : CatOn (Arr always), (∀ a, K.id a = ⟨trivial⟩) ∧
      (∀ a b c (f : Arr always a b) (g : Arr always b c), K.comp f g = ⟨trivial⟩) ∧
      always false true ∧ always true false ∧ false ≠ true ∧
      IsInverse K (⟨trivial⟩ : Arr always false true) (⟨trivial⟩ : Arr always true false) ∧
      ¬ IsIdentity K (⟨trivial⟩ : Arr always false true)) ∧
    (¬ ∀ (P : Type) (r : P → P → Prop) (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c)
      (K : CatOn (Arr r)), (∀ a, K.id a = ⟨hr a⟩) →
      (∀ a b c (f : Arr r a b) (g : Arr r b c), K.comp f g = ⟨ht a b c f.holds g.holds⟩) →
      ∀ a b, r a b → r b a → a = b) :=
  ⟨two_way, claim_fails⟩

end Arche.Lessons.Category.Thin
