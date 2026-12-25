set_option autoImplicit false

namespace Arche.Developments.EachItsOwn.Claim5

/-!
Certificate for the claim `m5` of `dev.logic.objects.dependent.each-its-own`: the problem "May every
and some change places?". Nothing in this file depends on any axioms.
-/

universe u v w

/-- `λ q. λ x. (π₁ q, (π₂ q) x)` -/
def swap {A : Type u} {D : Type v} {R : A → D → Type w} (q : Σ y, (x : A) → R x y) :
    (x : A) → Σ y, R x y :=
  fun x => ⟨q.1, q.2 x⟩

/-- `λ x. (x, e_x)`, for any type with equality -/
def diagonal (A : Type u) : (x : A) → Σ y : A, PLift (x = y) := fun x => ⟨x, ⟨rfl⟩⟩

/-- No `y` is equal to `0` and to `1`. -/
theorem none (q : Σ y : Bool, (x : Bool) → PLift (x = y)) : False :=
  Bool.false_ne_true ((q.2 false).down.trans (q.2 true).down.symm)

/-- The claim `m5`. It does not depend on any axioms. The type with exactly two elements is `Bool`. -/
theorem certificate :
    -- 1. the function, for all `A`, `D` and `R`; it returns the same `y` for every `x`
    (∀ (A : Type u) (D : Type v) (R : A → D → Type w),
      ∃ F : (Σ y, (x : A) → R x y) → (x : A) → Σ y, R x y, F = fun q x => ⟨q.1, q.2 x⟩) ∧
    -- 2. for the type with two elements and equality the second type has an element,
    Nonempty ((x : Bool) → Σ y : Bool, PLift (x = y)) ∧
    -- and the first has none
    ((Σ y : Bool, (x : Bool) → PLift (x = y)) → False) ∧
    -- so there is no function back for this `A`, `D` and `R`,
    ((((x : Bool) → Σ y : Bool, PLift (x = y)) → Σ y : Bool, (x : Bool) → PLift (x = y)) → False) ∧
    -- and none that would work for all `A`, `D` and `R`, in any universes
    (((A : Type u) → (D : Type v) → (R : A → D → Type w) →
      ((x : A) → Σ y, R x y) → Σ y, (x : A) → R x y) → False) := by
  refine ⟨fun _ _ _ => ⟨swap, rfl⟩, ⟨diagonal Bool⟩, none, fun F => none (F (diagonal Bool)),
    fun F => ?_⟩
  have q := F (ULift Bool) (ULift Bool) (fun x y => ULift (PLift (x.down = y.down)))
    fun x => ⟨⟨x.down⟩, ⟨⟨rfl⟩⟩⟩
  exact none ⟨q.1.down, fun x => (q.2 ⟨x⟩).down⟩

end Arche.Developments.EachItsOwn.Claim5
