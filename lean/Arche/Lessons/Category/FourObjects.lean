import Arche.Lessons.Category.ProductArrows

/-!
The category with four objects and nine arrows that Smith uses in §14.2 and §14.5 (issue 466). In Lean,
`f ≫ g` is the prose `g ∘ f`. The arrows are listed one by one, so each step of the two witnesses is a
look at the list.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FourObjects

open CategoryTheory Arche.Lessons.Category.Universal ProductArrows

/-- The objects. `X'` is the prose `X′`. -/
inductive Ob
  | X | X' | V | Y

/-- The arrows: four identities and five others. -/
inductive Arr : Ob → Ob → Type
  | one (A : Ob) : Arr A A
  | f : Arr .X .X'
  | g : Arr .X .X'
  | π₁ : Arr .V .X
  | π₂ : Arr .V .Y
  | h : Arr .V .X'

/-- The composites. The last two lines are the only ones without an identity. -/
def Arr.after : {A B D : Ob} → Arr A B → Arr B D → Arr A D
  | _, _, _, .one _, b => b
  | _, _, _, .f, .one _ => .f
  | _, _, _, .g, .one _ => .g
  | _, _, _, .π₁, .one _ => .π₁
  | _, _, _, .π₂, .one _ => .π₂
  | _, _, _, .h, .one _ => .h
  | _, _, _, .π₁, .f => .h
  | _, _, _, .π₁, .g => .h

/-- Step 1. An identity can be dropped on either side. -/
theorem dropOne {A B : Ob} (a : Arr A B) : (Arr.one A).after a = a ∧ a.after (.one B) = a :=
  ⟨rfl, by cases a <;> rfl⟩

/-- Step 1. Among three arrows in a row one is an identity, so composition is associative. -/
theorem regroup {A B D E : Ob} (a : Arr A B) (b : Arr B D) (c : Arr D E) :
    (a.after b).after c = a.after (b.after c) := by
  have single : (A = B ∧ HEq a (Arr.one A)) ∨ (B = D ∧ HEq b (Arr.one B)) ∨ (D = E ∧ HEq c (Arr.one D)) := by
    cases a <;> cases b <;> first
      | exact .inl ⟨rfl, HEq.rfl⟩
      | exact .inr (.inl ⟨rfl, HEq.rfl⟩)
      | (cases c; exact .inr (.inr ⟨rfl, HEq.rfl⟩))
  rcases single with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> obtain rfl := eq_of_heq e
  · rw [(dropOne b).1, (dropOne _).1]
  · rw [(dropOne a).2, (dropOne c).1]
  · rw [(dropOne _).2, (dropOne b).2]

instance four : Category.{0} Ob where
  Hom := Arr
  id := .one
  comp := Arr.after
  id_comp a := (dropOne a).1
  comp_id a := (dropOne a).2
  assoc := regroup

def f : Ob.X ⟶ Ob.X' := Arr.f
def g : Ob.X ⟶ Ob.X' := Arr.g
def p₁ : Ob.V ⟶ Ob.X := Arr.π₁
def p₂ : Ob.V ⟶ Ob.Y := Arr.π₂
def h : Ob.V ⟶ Ob.X' := Arr.h

/-- The stipulation: `f` and `g` differ, and both composites are `h`. -/
theorem stipulated : f ≠ g ∧ p₁ ≫ f = h ∧ p₁ ≫ g = h := ⟨nofun, rfl, rfl⟩

/-- Step 2. `V` with `π₁` and `π₂` is a product of `X` and `Y`. -/
theorem product : Product p₁ p₂ := by
  intro S a b
  -- Only `V` has arrows to both `X` and `Y`, one to each.
  obtain ⟨rfl, ha, hb⟩ : S = .V ∧ HEq a p₁ ∧ HEq b p₂ := by
    cases b <;> cases a
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  -- The only arrow `V ⟶ V` is the identity.
  refine ⟨𝟙 _, ⟨Category.id_comp _, Category.id_comp _⟩, fun u _ => ?_⟩
  cases u
  rfl

/-- Step 3. `π₁` is not epic. -/
theorem notEpic : ¬ Epi p₁ := fun epi =>
  stipulated.1 (epi.left_cancellation f g (stipulated.2.1.trans stipulated.2.2.symm))

/-- cat.terminal.projections-epic.witness-four-objects. -/
theorem projectionsEpicWitness :
    (f ≠ g ∧ p₁ ≫ f = h ∧ p₁ ≫ g = h) ∧ Product p₁ p₂ ∧ ¬ Epi p₁ ∧
    (¬ ∀ (C : Type) [Category.{0} C] {X Y P : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y), Product p₁ p₂ → Epi p₁) ∧
    IsEmpty (Ob.X ⟶ Ob.Y) :=
  ⟨stipulated, product, notEpic, fun claim => notEpic (claim Ob p₁ p₂ product), ⟨nofun⟩⟩

/-- cat.terminal.times-identity-faithful.witness-four-objects, step 1. `V` with `h` and `π₂` is a product of
`X'` and `Y`. -/
theorem secondProduct : Product h p₂ := by
  intro S a b
  -- Only `V` has arrows to both `X'` and `Y`, one to each.
  obtain ⟨rfl, ha, hb⟩ : S = .V ∧ HEq a h ∧ HEq b p₂ := by
    cases b <;> cases a
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  refine ⟨𝟙 _, ⟨Category.id_comp _, Category.id_comp _⟩, fun u _ => ?_⟩
  cases u
  rfl

/-- cat.terminal.times-identity-faithful.witness-four-objects. -/
theorem timesIdentityWitness :
    f ≠ g ∧ Product p₁ p₂ ∧ Product h p₂ ∧
    times product secondProduct f (𝟙 Ob.Y) = times product secondProduct g (𝟙 Ob.Y) ∧
    times product secondProduct f (𝟙 Ob.Y) = 𝟙 Ob.V ∧
    ¬ ∀ (C : Type) [Category.{0} C] {X X' Y P P' : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {q₁ : P' ⟶ X'}
      {q₂ : P' ⟶ Y} (hP : Product p₁ p₂) (hP' : Product q₁ q₂) (f g : X ⟶ X'),
      times hP hP' f (𝟙 Y) = times hP hP' g (𝟙 Y) → f = g := by
  -- Step 2. Both arrows are the mediating arrow of the same two arrows.
  have same : times product secondProduct f (𝟙 Ob.Y) = times product secondProduct g (𝟙 Ob.Y) := by
    unfold times
    rw [stipulated.2.1, stipulated.2.2]
  refine ⟨stipulated.1, product, secondProduct, same, ?_, fun claim =>
    stipulated.1 (claim Ob product secondProduct f g same)⟩
  generalize times product secondProduct f (𝟙 Ob.Y) = u
  cases u
  rfl

end Arche.Lessons.Category.FourObjects
