import Arche.Lessons.Category.TerminalObjects

set_option autoImplicit false

namespace Arche.Developments.CountingThrough.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.quotients.initial-iso.counting-through-everything`, stated in
the opening and in "Two ends".

`Initial` is the text's word: exactly one arrow to every object. In Lean, `f ≫ g` is first `f`, then `g`,
so the `g ∘ f` of the text. `s^[n] x` is `s` applied `n` times to `x`.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Initial)

universe u v

/-- A system: a set `X` with an element to start and a map `s : X → X`. -/
structure System : Type (u + 1) where
  X : Type u
  start : X
  step : X → X

/-- `f` is an arrow between two systems, in any universes: the start goes to the start, and a step to a
step. -/
def IsArrow {X : Type u} {Y : Type v} (x : X) (s : X → X) (y : Y) (t : Y → Y) (f : X → Y) : Prop :=
  f x = y ∧ ∀ z, f (s z) = t (f z)

/-- The arrows from the system `A` to the system `B`. -/
def Arr (A B : System.{u}) : Type u := {f : A.X → B.X // IsArrow A.start A.step B.start B.step f}

/-- The systems with these arrows, composed as maps, form a category. -/
instance : Category.{u} System.{u} where
  Hom := Arr
  id _ := ⟨fun z => z, rfl, fun _ => rfl⟩
  comp f g := ⟨fun z => g.1 (f.1 z), (congrArg g.1 f.2.1).trans g.2.1,
    fun z => (congrArg g.1 (f.2.2 z)).trans (g.2.2 _)⟩

/-- The numbers `0, 1, 2, …` with the start `0` and the step `n ↦ n + 1`. -/
def numbers : System.{0} := ⟨ℕ, 0, fun n => n + 1⟩

/-- A copy of the numbers in the universe `u`. -/
def numbersUp : System.{u} := ⟨ULift.{u} ℕ, ⟨0⟩, fun n => ⟨n.down + 1⟩⟩

/-- There is exactly one arrow from the numbers to a system, in any universe, and it sends `n` to
`s^n(x)`. -/
theorem from_numbers {X : Type u} (x : X) (s : X → X) (f : ℕ → X) :
    IsArrow 0 (fun n => n + 1) x s f ↔ f = fun n => s^[n] x := by
  constructor
  · rintro ⟨h0, hs⟩
    funext n
    induction n with
    | zero => exact h0
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]; exact hs n
  · rintro rfl
    exact ⟨rfl, fun n => Function.iterate_succ_apply' s n x⟩

theorem numbers_initial : Initial numbers := fun A =>
  ⟨⟨fun n => A.step^[n] A.start, (from_numbers _ _ _).mpr rfl⟩,
    fun g => Subtype.ext ((from_numbers _ _ _).mp g.2)⟩

theorem numbersUp_initial : Initial numbersUp.{u} := fun A =>
  ⟨⟨fun n => A.step^[n.down] A.start, rfl, fun n => Function.iterate_succ_apply' _ n.down _⟩,
    fun g => Subtype.ext (funext fun n => congrFun
      ((from_numbers A.start A.step fun k => g.1 ⟨k⟩).mp ⟨g.2.1, fun k => g.2.2 ⟨k⟩⟩) n.down)⟩

/-- An arrow carries `n` steps to `n` steps. -/
theorem arrow_iterate {X : Type u} {Y : Type v} {x : X} {s : X → X} {y : Y} {t : Y → Y} {f : X → Y}
    (h : IsArrow x s y t f) (n : ℕ) : f (s^[n] x) = t^[n] y := by
  induction n with
  | zero => exact h.1
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.2, ih]

/-- The seven weekdays. -/
inductive Weekday
  | monday | tuesday | wednesday | thursday | friday | saturday | sunday

/-- The next day. After Sunday comes Monday. -/
def Weekday.next : Weekday → Weekday
  | monday => tuesday
  | tuesday => wednesday
  | wednesday => thursday
  | thursday => friday
  | friday => saturday
  | saturday => sunday
  | sunday => monday

/-- The weekdays, with the start Monday. -/
def week : System.{0} := ⟨Weekday, .monday, Weekday.next⟩

/-- The numbers with the start `1` and doubling as the step. -/
def doubling : System.{0} := ⟨ℕ, 1, fun n => 2 * n⟩

/-- Claim `m1`. In the category of systems the identity and the composites are those of maps, and the
numbers are initial. To every system, in any universe, the only arrow from the numbers sends `n` to
`s^n(x)`. There is no arrow from the week to the numbers with doubling: after seven steps Monday comes
again, and doubling never comes back to its start. So the week is not initial. -/
theorem certificate :
    (∀ (A : System.{u}) (z : A.X), (𝟙 A : Arr A A).1 z = z) ∧
    (∀ (A B D : System.{u}) (f : A ⟶ B) (g : B ⟶ D) (z : A.X),
      (f ≫ g : Arr A D).1 z = (g : Arr B D).1 ((f : Arr A B).1 z)) ∧
    Initial numbers ∧
    (∀ (X : Type u) (x : X) (s : X → X) (f : ℕ → X),
      IsArrow 0 (fun n => n + 1) x s f ↔ f = fun n => s^[n] x) ∧
    Weekday.next^[7] .monday = .monday ∧
    (∀ n > 0, (fun k => 2 * k)^[n] 1 ≠ 1) ∧
    IsEmpty (week ⟶ doubling) ∧ ¬ Initial week := by
  have back : ∀ n > 0, (fun k => 2 * k)^[n] 1 ≠ 1 := fun n hn h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Function.iterate_succ_apply'] at h
    omega
  have none : IsEmpty (week ⟶ doubling) := ⟨fun f =>
    back 7 (by decide) ((arrow_iterate f.2 7).symm.trans f.2.1)⟩
  exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, numbers_initial, fun _ => from_numbers, rfl, back, none,
    fun h => none.false (h doubling).choose⟩

end Arche.Developments.CountingThrough.Claim1
