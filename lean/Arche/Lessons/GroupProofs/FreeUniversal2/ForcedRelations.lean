import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.GroupTheory.FreeGroup.Reduce

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.ForcedRelations

universe u v

variable {X : Type u} {G : Type v} [Group G]

/-- The value in `G` of the word `w` under `φ : X → G`: the product of the values of its letters,
where `(x, true)` stands for `x` and `(x, false)` for `x⁻¹`. -/
def value (φ : X → G) (w : List (X × Bool)) : G :=
  (w.map fun y => if y.2 then φ y.1 else (φ y.1)⁻¹).prod

theorem value_append (φ : X → G) (p q : List (X × Bool)) :
    value φ (p ++ q) = value φ p * value φ q := by simp [value]

/-- Deleting a pair of neighbouring inverse letters does not change the value. -/
theorem value_delete (φ : X → G) (p q : List (X × Bool)) (x : X) (b : Bool) :
    value φ (p ++ (x, b) :: (x, !b) :: q) = value φ (p ++ q) := by
  cases b <;> simp [value]

theorem value_red (φ : X → G) {w w' : List (X × Bool)} (h : FreeGroup.Red w w') :
    value φ w = value φ w' := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    cases step
    exact ih.trans (value_delete φ _ _ _ _)

/-- The value of a word equals the value of its reduced form. -/
theorem value_reduce [DecidableEq X] (φ : X → G) (w : List (X × Bool)) :
    value φ (FreeGroup.reduce w) = value φ w :=
  (value_red φ FreeGroup.reduce.red).symm

/-- In `F(X)` itself, with the symbols named by themselves, the value of a word is the element
that the word represents. -/
theorem value_of (w : List (X × Bool)) : value FreeGroup.of w = FreeGroup.mk w := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    have h : value FreeGroup.of (y :: w) = value FreeGroup.of [y] * value FreeGroup.of w :=
      value_append _ [y] w
    rw [h, ih]
    obtain ⟨x, b⟩ := y
    cases b
    · rw [show value FreeGroup.of [(x, false)] = FreeGroup.mk [(x, false)] by
        simp [value, FreeGroup.mk_eq_inv_of], FreeGroup.mul_mk]; rfl
    · rw [show value FreeGroup.of [(x, true)] = FreeGroup.mk [(x, true)] by
        simp [value, FreeGroup.mk_eq_of], FreeGroup.mul_mk]; rfl

/-- The value in `F(X)` of `w` is `ρ(w)`, read as an element of `F(X)`. -/
theorem toWord_value_of [DecidableEq X] (w : List (X × Bool)) :
    (value FreeGroup.of w).toWord = FreeGroup.reduce w := by
  rw [value_of, FreeGroup.toWord_mk]

/-- `grp.free.free-group-satisfies-only-forced-relations.proof-evaluate-in-the-free-group`.
First part: `ρ(w)` is empty, the product of the letters of `w` in `F(X)` is the identity, and
the value of `w` is the identity in every group are equivalent. Second part: a relation holds
in `F(X)` exactly when it holds for every choice of elements in every group. -/
theorem only_forced_relations [DecidableEq X] :
    (∀ w : List (X × Bool),
      (FreeGroup.reduce w = [] ↔ value (FreeGroup.of : X → FreeGroup X) w = 1) ∧
      (FreeGroup.reduce w = [] ↔
        ∀ (G : Type (max u v)) [Group G] (φ : X → G), value φ w = 1)) ∧
    ∀ p q : List (X × Bool),
      value (FreeGroup.of : X → FreeGroup X) p = value FreeGroup.of q ↔
        ∀ (G : Type (max u v)) [Group G] (φ : X → G), value φ p = value φ q := by
  have one_two {w : List (X × Bool)} (h : FreeGroup.reduce w = []) (G : Type (max u v)) [Group G]
      (φ : X → G) : value φ w = 1 := by
    rw [← value_reduce, h]; rfl
  -- the group `F(X)`, moved to the universe over which condition 2 quantifies
  have lifted (w : List (X × Bool)) :
      value (fun x => (ULift.up (FreeGroup.of x) : ULift.{v} (FreeGroup X))) w =
        ULift.up (value FreeGroup.of w) := by
    have h := map_list_prod (MulEquiv.ulift.{u, v} (α := FreeGroup X)).symm
      (w.map fun y => if y.2 then FreeGroup.of y.1 else (FreeGroup.of y.1)⁻¹)
    refine Eq.trans ?_ h.symm
    rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun y _ => ?_)
    obtain ⟨x, b⟩ := y
    cases b <;> rfl
  have reduced_iff (w : List (X × Bool)) :
      FreeGroup.reduce w = [] ↔ value (FreeGroup.of : X → FreeGroup X) w = 1 := by
    rw [← toWord_value_of, FreeGroup.toWord_eq_nil_iff]
  refine ⟨fun w => ⟨reduced_iff w, fun h G _ φ => one_two h G φ, fun h => ?_⟩, fun p q => ?_⟩
  · have := h (ULift.{v} (FreeGroup X)) fun x => ULift.up (FreeGroup.of x)
    rw [lifted] at this
    exact (reduced_iff w).mpr (congrArg ULift.down this)
  · constructor
    · intro h G _ φ
      -- `p q⁻¹` has trivial value in `F(X)`, so in every group
      have inv_value {H : Type (max u v)} [Group H] (ψ : X → H) :
          value ψ (FreeGroup.invRev q) = (value ψ q)⁻¹ := by
        rw [value, value, List.prod_inv_reverse, FreeGroup.invRev, List.map_reverse, List.map_map,
          List.map_map]
        refine congrArg (fun l => (List.reverse l).prod) (List.map_congr_left fun y _ => ?_)
        obtain ⟨x, b⟩ := y
        cases b <;> simp
      have hpq : FreeGroup.reduce (p ++ FreeGroup.invRev q) = [] := by
        rw [reduced_iff, value_append, h, value_of, value_of, ← FreeGroup.inv_mk, mul_inv_cancel]
      have := one_two hpq G φ
      rw [value_append, inv_value, mul_inv_eq_one] at this
      exact this
    · intro h
      have := h (ULift.{v} (FreeGroup X)) fun x => ULift.up (FreeGroup.of x)
      rw [lifted, lifted] at this
      exact congrArg ULift.down this

end Arche.Lessons.GroupProofs.FreeUniversal2.ForcedRelations
