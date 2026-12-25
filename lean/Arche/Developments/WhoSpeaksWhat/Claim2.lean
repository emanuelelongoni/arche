import Mathlib.Order.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

namespace Arche.Developments.WhoSpeaksWhat.Claim2

/-!
Certificate for the claim `m2` of `dev.alg.closure.from-relation.who-speaks-what`, stated in the sections
"There and back" and "The third question" and proved in the page's order.
-/

/-- The three properties of a closure operator on an ordered set. -/
def IsClosure {P : Type*} [PartialOrder P] (c : P → P) : Prop :=
  (∀ x, x ≤ c x) ∧ (∀ x x', x ≤ x' → c x ≤ c x') ∧ ∀ x, c (c x) = c x

section
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {f : P → Q} {g : Q → P}

/-- From `f(x) ≤ f(x)` follows `x ≤ g(f(x))`. -/
theorem there_back (h : ∀ x y, y ≤ f x ↔ x ≤ g y) (x : P) : x ≤ g (f x) := (h x (f x)).1 le_rfl

/-- If `x ≤ x'`, then `x ≤ x' ≤ g(f(x'))`, and so `f(x') ≤ f(x)`. -/
theorem turns (h : ∀ x y, y ≤ f x ↔ x ≤ g y) {x x' : P} (hx : x ≤ x') : f x' ≤ f x :=
  (h x (f x')).2 (hx.trans (there_back h x'))

/-- The rule read from the other side. -/
theorem swap (h : ∀ x y, y ≤ f x ↔ x ≤ g y) : ∀ y x, x ≤ g y ↔ y ≤ f x := fun y x => (h x y).symm

/-- The third answer is the first one. -/
theorem third (h : ∀ x y, y ≤ f x ↔ x ≤ g y) (x : P) : f (g (f x)) = f x :=
  le_antisymm (turns h (there_back h x)) (there_back (swap h) (f x))

/-- There and back is a closure operator. -/
theorem closure (h : ∀ x y, y ≤ f x ↔ x ≤ g y) : IsClosure fun x => g (f x) :=
  ⟨there_back h, fun _ _ hx => turns (swap h) (turns h hx), fun x => congrArg g (third h x)⟩

/-- The closed elements are the values of `g`. -/
theorem closed_iff (h : ∀ x y, y ≤ f x ↔ x ≤ g y) (x : P) : g (f x) = x ↔ x ∈ Set.range g :=
  ⟨fun e => ⟨f x, e⟩, by rintro ⟨y, rfl⟩; exact third (swap h) y⟩

end

/-- Claim m2, for all ordered sets `P` and `Q` and all maps `f`, `g` with the rule. The parts for `fg`
on `Q` are those of the box "What one gets for nothing". -/
theorem certificate (P Q : Type*) [PartialOrder P] [PartialOrder Q] (f : P → Q) (g : Q → P)
    (h : ∀ x y, y ≤ f x ↔ x ≤ g y) :
    (∀ x, x ≤ g (f x)) ∧ (∀ y, y ≤ f (g y)) ∧
    (∀ x x', x ≤ x' → f x' ≤ f x) ∧ (∀ y y', y ≤ y' → g y' ≤ g y) ∧
    (∀ x, f (g (f x)) = f x) ∧ (∀ y, g (f (g y)) = g y) ∧
    IsClosure (fun x => g (f x)) ∧ IsClosure (fun y => f (g y)) ∧
    (∀ x, g (f x) = x ↔ x ∈ Set.range g) ∧ (∀ y, f (g y) = y ↔ y ∈ Set.range f) ∧
    -- a bijection `e` between the values of `g` and the values of `f`: it is `f`, its inverse is `g`,
    -- and it turns the order round
    ∃ e : Set.range g ≃ Set.range f, (∀ x, (e x : Q) = f x) ∧ (∀ y, (e.symm y : P) = g y) ∧
      ∀ x x', x ≤ x' ↔ e x' ≤ e x := by
  have k := swap h
  refine ⟨there_back h, there_back k, fun _ _ => turns h, fun _ _ => turns k, third h, third k,
    closure h, closure k, closed_iff h, closed_iff k,
    ⟨fun x => ⟨f x, x, rfl⟩, fun y => ⟨g y, y, rfl⟩,
      fun x => Subtype.ext ((closed_iff h _).2 x.2), fun y => Subtype.ext ((closed_iff k _).2 y.2)⟩,
    fun _ => rfl, fun _ => rfl, fun x x' => ⟨fun hx => turns h hx, fun hx => ?_⟩⟩
  have back : g (f x) ≤ g (f x') := turns k hx
  rwa [(closed_iff h _).2 x.2, (closed_iff h _).2 x'.2] at back

end Arche.Developments.WhoSpeaksWhat.Claim2
