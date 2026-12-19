import Mathlib.Algebra.Group.Defs

set_option autoImplicit false

namespace Arche.Lessons.Foundations.NonemptySetMonoid

universe u

variable {X : Type u}

open Classical in
/-- grp.foundations.every-nonempty-set-a-monoid. Keep the first factor that is not `e`. -/
noncomputable def star (e x y : X) : X := if x = e then y else x

/-- The first case of the rule. -/
theorem star_e (e y : X) : star e e y = y := by
  classical
  exact ite_eq_left rfl

/-- The second case of the rule. -/
theorem star_ne {e x : X} (h : x ≠ e) (y : X) : star e x y = x := by
  classical
  exact ite_eq_right h

/-- grp.foundations.every-nonempty-set-a-monoid.proof-first-factor-that-counts step 1. -/
theorem identity (e x : X) : star e e x = x ∧ star e x e = x := by
  refine ⟨star_e e x, ?_⟩
  by_cases h : x = e
  · rw [h, star_e]
  · exact star_ne h e

open Classical in
/-- grp.foundations.every-nonempty-set-a-monoid.proof-first-factor-that-counts step 2. The first entry of
a list that is not `e`, or `e` if there is none. -/
noncomputable def first (e : X) : List X → X
  | [] => e
  | x :: l => if x = e then first e l else x

/-- Skip an entry equal to `e`, and stop at any other entry. -/
theorem first_cons (e x : X) (l : List X) : first e (x :: l) = star e x (first e l) := rfl

/-- grp.foundations.every-nonempty-set-a-monoid.proof-first-factor-that-counts step 2. -/
theorem two_factors (e x y : X) : star e x y = first e [x, y] := by
  rw [first_cons, first_cons, show first e [] = e from rfl, (identity e y).2]

/-- grp.foundations.every-nonempty-set-a-monoid.proof-first-factor-that-counts step 3. Both sides are the
first of the three factors that differs from `e`. -/
theorem three_factors (e x y z : X) :
    star e (star e x y) z = first e [x, y, z] ∧ star e x (star e y z) = first e [x, y, z] := by
  have list : first e [x, y, z] = star e x (star e y z) := by
    rw [first_cons, ← two_factors]
  refine ⟨?_, list.symm⟩
  rw [list]
  by_cases h : x = e
  · rw [h, star_e, star_e]
  · rw [star_ne h, star_ne h, star_ne h]

/-- grp.foundations.every-nonempty-set-a-monoid.proof-first-factor-that-counts steps 1–3 and the last
remark. The chosen element `e` is the identity, and no other element has an inverse. -/
theorem every_nonempty_set_a_monoid :
    (∀ (X : Type u) (e : X), ∃ m : Monoid X, m.one = e ∧
      (∀ y, m.mul e y = y) ∧ (∀ x y, x ≠ e → m.mul x y = x) ∧
      ∀ x, x ≠ e → ∀ y, m.mul x y ≠ e) ∧
    ∀ X : Type u, Nonempty X → Nonempty (Monoid X) := by
  have build (X : Type u) (e : X) : ∃ m : Monoid X, m.one = e ∧
      (∀ y, m.mul e y = y) ∧ (∀ x y, x ≠ e → m.mul x y = x) ∧
      ∀ x, x ≠ e → ∀ y, m.mul x y ≠ e := by
    refine ⟨{ one := e
              mul := star e
              one_mul := fun x => (identity e x).1
              mul_one := fun x => (identity e x).2
              mul_assoc := fun x y z => (three_factors e x y z).1.trans (three_factors e x y z).2.symm },
      rfl, star_e e, fun x y h => star_ne h y, fun x h y k => h ((star_ne h y).symm.trans k)⟩
  exact ⟨build, fun X ⟨e⟩ => ⟨(build X e).choose⟩⟩

end Arche.Lessons.Foundations.NonemptySetMonoid
