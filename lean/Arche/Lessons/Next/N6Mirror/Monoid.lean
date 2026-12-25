import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Tactic

/-!
The monoid with three elements in which the left factor wins: x.cat.mirror.monoid.solution.
In `SingleObj M` the arrows are the elements of `M` and `f ≫ g`, the prose `g ∘ f`, is `g * f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Mirror.Monoid

open CategoryTheory MulOpposite

universe u

/-- The three elements `1`, `a`, `b`. -/
inductive M : Type
  | one | a | b
  deriving DecidableEq

/-- `1` is neutral, and `x * y = x` for `x`, `y` among `a`, `b`. -/
def M.times : M → M → M
  | .one, y => y
  | .a, _ => .a
  | .b, _ => .b

/-- Step 1. A factor `1` can be left out, and otherwise both sides are the first factor. -/
theorem associative (x y z : M) : (x.times y).times z = x.times (y.times z) := by
  cases x with
  | one => rfl
  | a => rfl
  | b => rfl

theorem neutral (x : M) : M.one.times x = x ∧ x.times .one = x := by
  cases x <;> exact ⟨rfl, rfl⟩

instance : _root_.Monoid M where
  one := .one
  mul := M.times
  mul_assoc := associative
  one_mul x := (neutral x).1
  mul_one x := (neutral x).2

theorem left_wins {x : M} (hx : x ≠ 1) (y : M) : x * y = x := by
  cases x with
  | one => exact (hx rfl).elim
  | a => rfl
  | b => rfl

/-- Step 2. The images `c`, `d` of `a`, `b` are different and not `1`. In the opposite `c · d = c`,
because `a b = a`, and also `c · d = d c = d`. -/
theorem notIsomorphic : IsEmpty (M ≃* Mᵐᵒᵖ) := by
  refine ⟨fun e => ?_⟩
  let c : M := unop (e .a)
  let d : M := unop (e .b)
  have one : e 1 = 1 := e.map_one
  have hd : d ≠ 1 := by
    intro h
    have same : e .b = e 1 := by rw [one]; exact unop_injective h
    exact M.noConfusion (e.injective same)
  have differ : c ≠ d := fun h => M.noConfusion (e.injective (unop_injective h))
  have first : d * c = c := by
    have product : e (.a * .b) = e .a * e .b := e.map_mul _ _
    have ab : (M.a * M.b : M) = .a := rfl
    rw [ab] at product
    exact (congrArg unop product).symm
  have second : d * c = d := left_wins hd c
  exact differ (first.symm.trans second)

/-- Step 3. For a group inversion is an isomorphism to the opposite. -/
def inversion (G : Type u) [Group G] : G ≃* Gᵐᵒᵖ where
  toFun x := op x⁻¹
  invFun y := (unop y)⁻¹
  left_inv x := inv_inv x
  right_inv y := unop_injective (inv_inv (unop y))
  map_mul' x y := by
    change op (x * y)⁻¹ = op (y⁻¹ * x⁻¹)
    rw [mul_inv_rev]

/-- Step 3. In `M` no product with a factor `a` or `b` is `1`. -/
theorem noInverse (x : M) (hx : x ≠ 1) : ∀ y : M, x * y ≠ 1 ∧ y * x ≠ 1 := by
  intro y
  refine ⟨by rw [left_wins hx]; exact hx, ?_⟩
  by_cases hy : y = 1
  · rw [hy, one_mul]
    exact hx
  · rw [left_wins hy]
    exact hy

/-- Step 4. An equivalence of the categories is bijective on the arrows of the only object, so it is
an isomorphism of the monoids. -/
theorem isomorphismOfEquivalence {P Q : Type u} [_root_.Monoid P] [_root_.Monoid Q]
    (E : SingleObj P ≌ SingleObj Q) : Nonempty (P ≃* Q) := by
  let s : SingleObj P := SingleObj.star P
  let f : P → Q := fun x => E.functor.map (show s ⟶ s from x)
  have bijective : Function.Bijective f :=
    ⟨fun _ _ h => E.functor.map_injective h, fun y => E.functor.map_surjective y⟩
  -- `x * y` is the composite `x ∘ y`.
  have product (x y : P) : f (x * y) = f x * f y :=
    E.functor.map_comp (show s ⟶ s from y) (show s ⟶ s from x)
  exact ⟨{ Equiv.ofBijective f bijective with map_mul' := product }⟩

/-- x.cat.mirror.monoid.solution, parts (a) to (d). -/
theorem monoidSolution :
    -- (a) The rule `1 y = y`, `x 1 = x`, `x y = x` for `x`, `y` among `a`, `b` is associative.
    ((∀ x : M, M.one.times x = x ∧ x.times .one = x) ∧
      (∀ x y : M, x ≠ .one → y ≠ .one → x.times y = x) ∧
      ∀ x y z : M, (x.times y).times z = x.times (y.times z)) ∧
    -- (b) `M` and its opposite are not isomorphic.
    IsEmpty (M ≃* Mᵐᵒᵖ) ∧
    -- (c) Inversion is an isomorphism from a group to its opposite. In `M` there are no inverses.
    ((∀ (G : Type u) [Group G], ∃ e : G ≃* Gᵐᵒᵖ, ∀ x, e x = op x⁻¹) ∧
      ∀ x : M, x ≠ 1 → ∀ y : M, x * y ≠ 1 ∧ y * x ≠ 1) ∧
    -- (d) The two categories with one object are not equivalent.
    IsEmpty (SingleObj M ≌ SingleObj Mᵐᵒᵖ) := by
  refine ⟨⟨neutral, fun x y hx _ => left_wins hx y, associative⟩, notIsomorphic,
    ⟨fun G _ => ⟨inversion G, fun _ => rfl⟩, noInverse⟩, ⟨fun E => ?_⟩⟩
  obtain ⟨e⟩ := isomorphismOfEquivalence E
  exact notIsomorphic.false e

end Arche.Lessons.Next.N6Mirror.Monoid
