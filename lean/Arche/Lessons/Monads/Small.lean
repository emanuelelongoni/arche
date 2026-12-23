import Mathlib

namespace Arche.Lessons.Monads.Small

universe u v
variable {X Y : Type u}

def pointed (x : X) : Option X → X
  | none => x
  | some y => y

def PointLaw (a : Option X → X) : Prop :=
  (∀ x, a (some x) = x) ∧
  ∀ t : Option (Option X), a t.join = a (t.map a)

/-- x.cat.monads.small.solution (a). Recover the point by evaluation at none. -/
theorem points (a : Option X → X) :
    PointLaw a ↔ ∃! x, a = pointed x := by
  constructor
  · intro h
    refine ⟨a none, ?_, ?_⟩
    · funext t
      cases t with
      | none => rfl
      | some x => exact h.1 x
    · intro y hy
      rw [hy]
      rfl
  · rintro ⟨x, rfl, _⟩
    refine ⟨fun _ => rfl, ?_⟩
    rintro (_ | (_ | y)) <;> rfl

/-- x.cat.monads.small.solution (a), the morphisms. -/
theorem pointMaps (x : X) (y : Y) (f : X → Y) :
    (∀ t, f (pointed x t) = pointed y (t.map f)) ↔ f x = y := by
  refine ⟨fun h => h none, ?_⟩
  intro h t
  cases t
  · exact h
  · rfl

variable {M : Type v} [Monoid M]

def ActionLaw (a : M × X → X) : Prop :=
  (∀ x, a (1, x) = x) ∧
  ∀ t : M × M × X, a (t.1 * t.2.1, t.2.2) = a (Prod.map id a t)

/-- x.cat.monads.small.solution (b). Curry the structure map. -/
theorem actions (a : M × X → X) :
    ActionLaw a ↔ (∀ x, Function.curry a 1 x = x) ∧
      ∀ m n x, Function.curry a m (Function.curry a n x) = Function.curry a (m*n) x := by
  constructor
  · intro h
    exact ⟨h.1, fun m n x => (h.2 (m,n,x)).symm⟩
  · intro h
    exact ⟨h.1, fun ⟨m,n,x⟩ => (h.2 m n x).symm⟩

omit [Monoid M] in
/-- x.cat.monads.small.solution (b), equivariance. -/
theorem actionMaps (a : M × X → X) (b : M × Y → Y) (f : X → Y) :
    (∀ t, f (a t) = b (Prod.map id f t)) ↔
      ∀ m x, f (a (m,x)) = b (m,f x) :=
  ⟨fun h m x => h (m,x), fun h ⟨m,x⟩ => h m x⟩

def ConstantLaw (a : Unit → X) : Prop :=
  (∀ x : X, a () = x) ∧ ∀ t : Unit, a t = a (id t)

/-- x.cat.monads.small.solution (c). The unit forces every element to be the value at star. -/
theorem singletons (X : Type u) :
    (∃ a : Unit → X, ConstantLaw a) ↔ ∃! _ : X, True := by
  constructor
  · rintro ⟨a, h, _⟩
    exact ⟨a (), trivial, fun x _ => (h x).symm⟩
  · rintro ⟨x, _, h⟩
    exact ⟨fun _ => x, fun y => (h y trivial).symm, fun _ => rfl⟩

/-- x.cat.monads.small.solution (c), every map preserves the structure. -/
theorem singletonMaps (a : Unit → X) (b : Unit → Y) (hb : ConstantLaw b)
    (f : X → Y) (t : Unit) : f (a t) = b t :=
  (hb.1 _).symm

/-- x.cat.monads.small.solution. Combined conclusions. -/
theorem certificate :
    (∀ (a : Option X → X), PointLaw a ↔ ∃! x, a = pointed x) ∧
    (∀ (x : X) (y : Y) (f : X → Y), (∀ t, f (pointed x t) = pointed y (t.map f)) ↔ f x = y) ∧
    (∀ (a : M × X → X), ActionLaw a ↔ (∀ x, Function.curry a 1 x = x) ∧
      ∀ m n x, Function.curry a m (Function.curry a n x) = Function.curry a (m*n) x) ∧
    (∀ (a : M × X → X) (b : M × Y → Y) (f : X → Y), (∀ t, f (a t) = b (Prod.map id f t)) ↔
      ∀ m x, f (a (m,x)) = b (m,f x)) ∧
    ((∃ a : Unit → X, ConstantLaw a) ↔ ∃! _ : X, True) ∧
    (∀ (a : Unit → X) (b : Unit → Y), ConstantLaw b → ∀ (f : X → Y) (t : Unit), f (a t) = b t) :=
  ⟨points, pointMaps, actions, actionMaps, singletons X, singletonMaps⟩

end Arche.Lessons.Monads.Small
