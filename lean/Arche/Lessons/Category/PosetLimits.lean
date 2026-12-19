import Arche.Lessons.Category.Thin
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Order.Bounds.Basic

/-!
B.x4.6. In diagram order, `f ≫ g` is the prose g ∘ f.
Only the bundled exercise retains nonemptiness. No proof uses it.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.PosetLimits

open CategoryTheory

universe u v w t v' w'

variable {J : Type w} [Category.{v} J]

section
variable {C : Type u} [Category.{t} C]

/-- x.cat.order.poset-limit part 1, incoming legs. -/
structure Cone (F : J ⥤ C) (b : C) where
  leg : ∀ i, b ⟶ F.obj i
  comm : ∀ {i j} (φ : i ⟶ j), leg i ≫ F.map φ = leg j

/-- x.cat.order.poset-limit part 1, outgoing legs. -/
structure Cocone (F : J ⥤ C) (c : C) where
  leg : ∀ i, F.obj i ⟶ c
  comm : ∀ {i j} (φ : i ⟶ j), F.map φ ≫ leg j = leg i

variable {F : J ⥤ C}

/-- x.cat.order.poset-limit part 2, universal cone. -/
def IsLimit {l : C} (lam : Cone F l) : Prop :=
  ∀ (b : C) (β : Cone F b), ∃! h : b ⟶ l, ∀ i, h ≫ lam.leg i = β.leg i

/-- x.cat.order.poset-limit part 3, universal cocone. -/
def IsColimit {u : C} (ε : Cocone F u) : Prop :=
  ∀ (c : C) (γ : Cocone F c), ∃! h : u ⟶ c, ∀ i, ε.leg i ≫ h = γ.leg i

end

/-- x.cat.order.poset-limit.solution step 1, identities and composition. -/
@[reducible] def posetCat (P : Type u) [PartialOrder P] : Category.{0} P :=
  (Thin.thinCat (r := fun a b : P => a ≤ b) (fun a => le_refl a)
    (fun _ _ _ => le_trans)).toCategory

attribute [local instance] posetCat

variable {P : Type u} [PartialOrder P] {a b c l l' u₀ u₁ : P} {F : J ⥤ P}

/-- x.cat.order.poset-limit.solution step 1, arrow interpretation. -/
theorem arrow_iff : Nonempty (a ⟶ b) ↔ a ≤ b :=
  ⟨fun ⟨f⟩ => f.holds, fun h => ⟨⟨h⟩⟩⟩

/-- x.cat.order.poset-limit.solution step 1. -/
theorem ends (f g : a ⟶ b) : f = g := Thin.ends f g

/-- x.cat.order.poset-limit.solution step 2. -/
theorem cone_iff : Nonempty (Cone F b) ↔ b ∈ lowerBounds (Set.range F.obj) := by
  constructor
  · rintro ⟨β⟩ _ ⟨i, rfl⟩
    exact arrow_iff.mp ⟨β.leg i⟩
  · intro hb
    exact ⟨{ leg := fun i => ⟨hb (Set.mem_range_self i)⟩
             comm := fun _ => ends _ _ }⟩

/-- x.cat.order.poset-limit.solution step 2. -/
theorem cone_unique (β β' : Cone F b) : β = β' := by
  obtain ⟨f, hf⟩ := β
  obtain ⟨g, hg⟩ := β'
  have e : f = g := funext fun i => ends (f i) (g i)
  cases e
  rfl

/-- x.cat.order.poset-limit.solution step 3. -/
theorem limit_bound (lam : Cone F l) : IsLimit lam → IsGLB (Set.range F.obj) l := by
  intro H
  refine ⟨cone_iff.mp ⟨lam⟩, ?_⟩
  intro b hb
  obtain ⟨β⟩ := cone_iff.mpr hb
  obtain ⟨h, _, _⟩ := H b β
  exact arrow_iff.mp ⟨h⟩

/-- x.cat.order.poset-limit.solution step 4. -/
theorem bound_limit : IsGLB (Set.range F.obj) l → ∃ lam : Cone F l, IsLimit lam := by
  intro H
  obtain ⟨lam⟩ := cone_iff.mpr H.1
  refine ⟨lam, ?_⟩
  intro b β
  have hh : Nonempty (b ⟶ l) := arrow_iff.mpr (H.2 (cone_iff.mp ⟨β⟩))
  obtain ⟨h⟩ := hh
  exact ⟨h, fun _ => ends _ _, fun _ _ => ends _ _⟩

/-- x.cat.order.poset-limit.solution step 5. -/
theorem limit_unique (p : Cone F l) (q : Cone F l')
    (hp : IsLimit p) (hq : IsLimit q) : l = l' := by
  have A := limit_bound p hp
  have B := limit_bound q hq
  exact le_antisymm (B.2 A.1) (A.2 B.1)

/-- x.cat.order.poset-limit.solution step 6. -/
theorem cocone_iff : Nonempty (Cocone F c) ↔ c ∈ upperBounds (Set.range F.obj) := by
  constructor
  · rintro ⟨γ⟩ _ ⟨i, rfl⟩
    exact arrow_iff.mp ⟨γ.leg i⟩
  · intro hb
    exact ⟨{ leg := fun i => ⟨hb (Set.mem_range_self i)⟩
             comm := fun _ => ends _ _ }⟩

/-- x.cat.order.poset-limit.solution step 6. -/
theorem cocone_unique (γ γ' : Cocone F c) : γ = γ' := by
  obtain ⟨f, hf⟩ := γ
  obtain ⟨g, hg⟩ := γ'
  have e : f = g := funext fun i => ends (f i) (g i)
  cases e
  rfl

/-- x.cat.order.poset-limit.solution step 7. -/
theorem colimit_bound (ε : Cocone F u₀) : IsColimit ε → IsLUB (Set.range F.obj) u₀ := by
  intro H
  refine ⟨cocone_iff.mp ⟨ε⟩, ?_⟩
  intro c hb
  obtain ⟨γ⟩ := cocone_iff.mpr hb
  obtain ⟨h, _, _⟩ := H c γ
  exact arrow_iff.mp ⟨h⟩

/-- x.cat.order.poset-limit.solution step 8. -/
theorem bound_colimit : IsLUB (Set.range F.obj) u₀ → ∃ ε : Cocone F u₀, IsColimit ε := by
  intro H
  obtain ⟨ε⟩ := cocone_iff.mpr H.1
  refine ⟨ε, ?_⟩
  intro c γ
  have hh : Nonempty (u₀ ⟶ c) := arrow_iff.mpr (H.2 (cocone_iff.mp ⟨γ⟩))
  obtain ⟨h⟩ := hh
  exact ⟨h, fun _ => ends _ _, fun _ _ => ends _ _⟩

/-- x.cat.order.poset-limit.solution step 9. -/
theorem colimit_unique (p : Cocone F u₀) (q : Cocone F u₁)
    (hp : IsColimit p) (hq : IsColimit q) : u₀ = u₁ := by
  have A := colimit_bound p hp
  have B := colimit_bound q hq
  exact le_antisymm (A.2 B.1) (B.2 A.1)

/-- x.cat.order.poset-limit.solution steps 1–9, all three parts of x.cat.order.poset-limit. -/
theorem exercise [Nonempty J] (F : J ⥤ P) :
    (((∀ b, (Nonempty (Cone F b) ↔ b ∈ lowerBounds (Set.range F.obj)) ∧
        ∀ p q : Cone F b, p = q)) ∧
     ((∀ c, (Nonempty (Cocone F c) ↔ c ∈ upperBounds (Set.range F.obj)) ∧
        ∀ p q : Cocone F c, p = q))) ∧
    ((∀ l, (∃ lam : Cone F l, IsLimit lam) ↔ IsGLB (Set.range F.obj) l) ∧
      (∀ l l', (∃ lam : Cone F l, IsLimit lam) → (∃ lam : Cone F l', IsLimit lam) → l = l')) ∧
    ((∀ u₀, (∃ ε : Cocone F u₀, IsColimit ε) ↔ IsLUB (Set.range F.obj) u₀) ∧
      (∀ u₀ u₁, (∃ ε : Cocone F u₀, IsColimit ε) → (∃ ε : Cocone F u₁, IsColimit ε) → u₀ = u₁)) :=
  ⟨⟨fun _ => ⟨cone_iff, cone_unique⟩, fun _ => ⟨cocone_iff, cocone_unique⟩⟩,
    ⟨fun _ => ⟨fun ⟨p, hp⟩ => limit_bound p hp, bound_limit⟩,
      fun _ _ ⟨p, hp⟩ ⟨q, hq⟩ => limit_unique p q hp hq⟩,
    ⟨fun _ => ⟨fun ⟨p, hp⟩ => colimit_bound p hp, bound_colimit⟩,
      fun _ _ ⟨p, hp⟩ ⟨q, hq⟩ => colimit_unique p q hp hq⟩⟩

/-- x.cat.order.poset-limit.solution closing paragraph 1, existence. -/
theorem existence (F : J ⥤ P) :
    ((∃ l, ∃ lam : Cone F l, IsLimit lam) ↔ ∃ l, IsGLB (Set.range F.obj) l) ∧
    ((∃ u, ∃ ε : Cocone F u, IsColimit ε) ↔ ∃ u, IsLUB (Set.range F.obj) u) :=
  ⟨⟨fun ⟨l, p, hp⟩ => ⟨l, limit_bound p hp⟩, fun ⟨l, h⟩ => ⟨l, bound_limit h⟩⟩,
   ⟨fun ⟨u, p, hp⟩ => ⟨u, colimit_bound p hp⟩, fun ⟨u, h⟩ => ⟨u, bound_colimit h⟩⟩⟩

/-- x.cat.order.poset-limit.solution closing paragraph 1, invariance of vertices. -/
theorem values_only {J' : Type w'} [Category.{v'} J'] {G : J' ⥤ P}
    (e : Set.range F.obj = Set.range G.obj) (l : P) :
    ((∃ p : Cone F l, IsLimit p) ↔ ∃ q : Cone G l, IsLimit q) ∧
    ((∃ p : Cocone F l, IsColimit p) ↔ ∃ q : Cocone G l, IsColimit q) := by
  constructor
  · constructor
    · rintro ⟨p, hp⟩
      apply bound_limit
      rw [← e]
      exact limit_bound p hp
    · rintro ⟨q, hq⟩
      apply bound_limit
      rw [e]
      exact limit_bound q hq
  · constructor
    · rintro ⟨p, hp⟩
      apply bound_colimit
      rw [← e]
      exact colimit_bound p hp
    · rintro ⟨q, hq⟩
      apply bound_colimit
      rw [e]
      exact colimit_bound q hq

/-- x.cat.order.poset-limit.solution closing paragraph 2, empty diagram. -/
theorem empty_diagram [IsEmpty J] (F : J ⥤ P) :
    (∀ x, x ∈ lowerBounds (Set.range F.obj) ∧ x ∈ upperBounds (Set.range F.obj)) ∧
    (∀ l, (∃ p : Cone F l, IsLimit p) ↔ ∀ b, b ≤ l) ∧
    (∀ u, (∃ p : Cocone F u, IsColimit p) ↔ ∀ c, u ≤ c) := by
  have bounds : ∀ x, x ∈ lowerBounds (Set.range F.obj) ∧ x ∈ upperBounds (Set.range F.obj) := by
    intro x
    constructor
    · rintro _ ⟨i, _⟩
      exact isEmptyElim i
    · rintro _ ⟨i, _⟩
      exact isEmptyElim i
  refine ⟨bounds, ?_, ?_⟩
  · intro l
    exact ⟨fun ⟨p, hp⟩ b => (limit_bound p hp).2 (bounds b).1,
      fun h => bound_limit ⟨(bounds l).1, fun {b} _ => h b⟩⟩
  · intro u
    exact ⟨fun ⟨p, hp⟩ c => (colimit_bound p hp).2 (bounds c).2,
      fun h => bound_colimit ⟨(bounds u).2, fun {c} _ => h c⟩⟩

end Arche.Lessons.Category.PosetLimits
