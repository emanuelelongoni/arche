import Mathlib.Order.CompleteLattice.Basic

/-! # When a map out of a complete lattice has an adjoint

`L` is a complete lattice and `Q` is only partially ordered. So "the supremum of `f(S)`" is
expressed by `IsLUB`, and `sSup` is used in `L` alone. -/

namespace Arche.Lessons.First.W2Closure.Adjoint

variable {L Q : Type*} [CompleteLattice L] [PartialOrder Q] {f : L → Q}

/-- Condition (a) for a given map `g`. -/
def Answers (f : L → Q) (g : Q → L) : Prop := ∀ x y, f x ≤ y ↔ x ≤ g y

/-- Condition (b): `f(sup S)` is the supremum of `f(S)` in `Q`. -/
def PreservesSup (f : L → Q) : Prop := ∀ S : Set L, IsLUB (f '' S) (f (sSup S))

/-- The set `S_y` of all `x` that fit. -/
def fits (f : L → Q) (y : Q) : Set L := {x | f x ≤ y}

/-- Step 1. The upper bounds of `f(S)` are exactly the `y` with `f(sup S) ≤ y`, so `f(sup S)` is
the least of them. -/
theorem preserves {g : Q → L} (h : Answers f g) : PreservesSup f := by
  intro S
  have bounds (y : Q) : f (sSup S) ≤ y ↔ y ∈ upperBounds (f '' S) :=
    calc f (sSup S) ≤ y ↔ sSup S ≤ g y := h _ _
      _ ↔ ∀ x ∈ S, x ≤ g y := sSup_le_iff
      _ ↔ ∀ x ∈ S, f x ≤ y := forall₂_congr fun x _ => (h x y).symm
      _ ↔ y ∈ upperBounds (f '' S) :=
        ⟨fun hy => by rintro _ ⟨x, hx, rfl⟩; exact hy x hx, fun hy x hx => hy ⟨x, hx, rfl⟩⟩
  exact ⟨(bounds _).1 le_rfl, fun y hy => (bounds y).2 hy⟩

/-- Step 2. `g(y)` belongs to `S_y` and is above all its elements. -/
theorem greatest {g : Q → L} (h : Answers f g) (y : Q) : IsGreatest (fits f y) (g y) :=
  ⟨(h _ _).2 le_rfl, fun _ hx => (h _ _).1 hx⟩

/-- Step 2, the formula: a greatest element is the supremum. -/
theorem formula {g : Q → L} (h : Answers f g) (y : Q) : g y = sSup (fits f y) :=
  le_antisymm (le_sSup (greatest h y).1) (sSup_le (greatest h y).2)

/-- Step 3, first part. If `x ≤ x'`, then `x' = sup {x, x'}`, so `f(x')` is above `f(x)`. -/
theorem order (h : PreservesSup f) {x x' : L} (le : x ≤ x') : f x ≤ f x' := by
  have top : sSup {x, x'} = x' := by rw [sSup_pair, sup_eq_right.2 le]
  have lub := h {x, x'}
  rw [top] at lub
  exact lub.1 (Set.mem_image_of_mem f (Set.mem_insert x {x'}))

/-- Step 3. If `f` preserves suprema, then `y ↦ sup S_y` satisfies (a). -/
theorem answers (h : PreservesSup f) : Answers f fun y => sSup (fits f y) := by
  intro x y
  refine ⟨fun hx => le_sSup hx, fun hx => ?_⟩
  have bound : y ∈ upperBounds (f '' fits f y) := Set.forall_mem_image.2 fun _ hz => hz
  exact (order h hx).trans ((h (fits f y)).2 bound)

/-- `alg.closure.adjoint-exists.proof`: (a) and (b) are equivalent; and a map `g` as in (a) is
given by `g(y) = sup {x : f(x) ≤ y}`, which is the greatest `x` with `f(x) ≤ y`. -/
theorem adjoint_exists (f : L → Q) :
    ((∃ g : Q → L, ∀ x y, f x ≤ y ↔ x ≤ g y) ↔
      ∀ S : Set L, IsLUB (f '' S) (f (sSup S))) ∧
    ∀ g : Q → L, (∀ x y, f x ≤ y ↔ x ≤ g y) →
      ∀ y, g y = sSup {x | f x ≤ y} ∧ IsGreatest {x | f x ≤ y} (g y) :=
  ⟨⟨fun ⟨_, h⟩ => preserves h, fun h => ⟨_, answers h⟩⟩,
    fun _ h y => ⟨formula h y, greatest h y⟩⟩

end Arche.Lessons.First.W2Closure.Adjoint
