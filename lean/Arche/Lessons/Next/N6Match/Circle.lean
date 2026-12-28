import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Tactic

/-!
# Systems without a solution

`no_solution` certifies `cat.match.false-nonempty.witness`.

A diagram of sets is given by a quiver `V` of places and arrows and a prefunctor `D : V ⥤q Type`. It
is the same as a functor on the category `Paths V` of the ways in `V`, and the elements of the limit of
this functor are the matching families of `D`.
-/

namespace Arche.Lessons.Next.N6Match.Circle

open CategoryTheory Limits

/-- The matching families of a diagram: an entry in each set, and each arrow sends the entry at its
beginning to the entry at its end. -/
def Matching {V : Type} [Quiver.{0} V] (D : V ⥤q Type) : Type :=
  {x : ∀ v, D.obj v // ∀ (v w : V) (e : v ⟶ w), D.map e (x v) = x w}

/-- The limit of a diagram of sets is the set of its matching families. -/
noncomputable def limitEquiv {V : Type} [Quiver.{0} V] (D : V ⥤q Type) :
    limit (Paths.lift D) ≃ Matching D :=
  (Types.limitEquivSections _).trans
    { toFun := fun x => ⟨x.1, fun v w e => by
        have := x.2 (Quiver.Hom.toPath e : (Paths.of V).obj v ⟶ (Paths.of V).obj w)
        rwa [Paths.lift_toPath] at this⟩
      invFun := fun x => ⟨x.1, by
        intro v w p
        induction p with
        | nil => rfl
        | cons p e ih =>
          exact (congrArg (D.map e) ih).trans (x.2 _ _ e)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ## Step 1: four copies of the integers in a circle -/

/-- Four places in a circle, with one arrow from each to the next. -/
structure Four where
  /-- The number of the place. -/
  no : Fin 4

instance : Quiver.{0} Four := ⟨fun i j => PLift (j.no = i.no + 1)⟩

/-- At each place `ℤ`, and as each arrow `h ↦ h + 1`. -/
def staircase : Four ⥤q Type where
  obj _ := ℤ
  map _ := ↾fun h : ℤ => h + 1

theorem staircase_empty : IsEmpty (Matching staircase) := by
  refine ⟨fun ⟨h, m⟩ => ?_⟩
  let h' : Fin 4 → ℤ := fun i => h ⟨i⟩
  have h2 : h' 0 + 1 = h' 1 := m ⟨0⟩ ⟨1⟩ ⟨rfl⟩
  have h3 : h' 1 + 1 = h' 2 := m ⟨1⟩ ⟨2⟩ ⟨rfl⟩
  have h4 : h' 2 + 1 = h' 3 := m ⟨2⟩ ⟨3⟩ ⟨rfl⟩
  have h1 : h' 3 + 1 = h' 0 := m ⟨3⟩ ⟨0⟩ ⟨rfl⟩
  have : h' 0 = h' 0 + 4 := by linarith
  linarith

/-- If the condition of the arrow that begins at `k` is left out, there are solutions. -/
theorem staircase_without_one (k : Fin 4) :
    ∃ h : Fin 4 → ℤ, ∀ i, i ≠ k → h i + 1 = h (i + 1) := by
  refine ⟨fun i => ((i - (k + 1) : Fin 4) : ℕ), ?_⟩
  revert k
  decide

/-! ## Step 2: an endless chain of inclusions -/

/-- The places `0, 1, 2, …`, with one arrow from `n + 1` to `n`. -/
structure Endless where
  /-- The number of the place. -/
  no : ℕ

instance : Quiver.{0} Endless := ⟨fun m n => PLift (m.no = n.no + 1)⟩

/-- At the place `n` the set `{n, n + 1, …}`, and as arrows the inclusions. -/
def tails : Endless ⥤q Type where
  obj n := {x : ℕ // n.no ≤ x}
  map {m n} e := ↾fun x : {x : ℕ // m.no ≤ x} =>
    (⟨x.1, (Nat.le_succ _).trans (e.down.symm.le.trans x.2)⟩ : {x : ℕ // n.no ≤ x})

theorem tails_empty : IsEmpty (Matching tails) := by
  refine ⟨fun ⟨x, m⟩ => ?_⟩
  let x' : ∀ n : ℕ, {x : ℕ // n ≤ x} := fun n => x ⟨n⟩
  have step : ∀ n : ℕ, (x' (n + 1)).1 = (x' n).1 := fun n =>
    congrArg Subtype.val (m ⟨n + 1⟩ ⟨n⟩ ⟨rfl⟩)
  have same : ∀ n : ℕ, (x' n).1 = (x' 0).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [step, ih]
  have := (x' ((x' 0).1 + 1)).2
  rw [same ((x' 0).1 + 1)] at this
  omega

/-- For the first `n` sets alone, `x = n` is a solution. -/
theorem tails_first (n : ℕ) :
    ∃ x : ∀ i : Fin n, {x : ℕ // (i : ℕ) ≤ x}, (∀ i, (x i).1 = n) ∧
      ∀ i j : Fin n, (i : ℕ) = j + 1 → (x i).1 = (x j).1 :=
  ⟨fun i => ⟨n, i.2.le⟩, fun _ => rfl, fun _ _ _ => rfl⟩

/-! ## Step 3: one arrow from a set to itself -/

/-- One place with one arrow from it to itself. -/
def Loop : Type := Unit

instance : Quiver.{0} Loop := ⟨fun _ _ => Unit⟩

/-- A set with two elements, and the arrow exchanges them. -/
def exchange : Loop ⥤q Type where
  obj _ := Bool
  map _ := ↾not

theorem exchange_empty : IsEmpty (Matching exchange) := by
  refine ⟨fun ⟨x, m⟩ => ?_⟩
  have : (!(x () : Bool)) = x () := m () () ()
  revert this
  cases (x () : Bool) <;> decide

/-! ## The claim -/

/-- `cat.match.false-nonempty.witness`: the three diagrams of nonempty sets have no matching family, so
their limits are empty; the first has solutions when any one condition is left out, and the
second when it is cut off. So it is false that a small diagram of nonempty sets has a nonempty limit. -/
theorem no_solution :
    ((∀ v, Nonempty (staircase.obj v)) ∧ IsEmpty (Matching staircase) ∧
      IsEmpty (limit (Paths.lift staircase)) ∧
      ∀ k : Fin 4, ∃ h : Fin 4 → ℤ, ∀ i, i ≠ k → h i + 1 = h (i + 1)) ∧
    ((∀ v, Nonempty (tails.obj v)) ∧ IsEmpty (Matching tails) ∧
      IsEmpty (limit (Paths.lift tails)) ∧
      ∀ n : ℕ, ∃ x : ∀ i : Fin n, {x : ℕ // (i : ℕ) ≤ x}, (∀ i, (x i).1 = n) ∧
        ∀ i j : Fin n, (i : ℕ) = j + 1 → (x i).1 = (x j).1) ∧
    ((∀ v, Nonempty (exchange.obj v)) ∧ IsEmpty (Matching exchange) ∧
      IsEmpty (limit (Paths.lift exchange))) ∧
    ¬ ∀ (J : Type) [SmallCategory J] (F : J ⥤ Type),
        (∀ j, Nonempty (F.obj j)) → Nonempty (limit F) := by
  have empty {V : Type} [Quiver.{0} V] (D : V ⥤q Type) (h : IsEmpty (Matching D)) :
      IsEmpty (limit (Paths.lift D)) := (limitEquiv D).isEmpty_congr.mpr h
  have full : ∀ v, Nonempty (staircase.obj v) := fun _ => ⟨(0 : ℤ)⟩
  refine ⟨⟨full, staircase_empty, empty _ staircase_empty, staircase_without_one⟩,
    ⟨fun v => ⟨(⟨v.no, le_rfl⟩ : {x : ℕ // v.no ≤ x})⟩, tails_empty,
      empty _ tails_empty, tails_first⟩,
    ⟨fun _ => ⟨true⟩, exchange_empty, empty _ exchange_empty⟩, fun claim => ?_⟩
  exact not_isEmpty_iff.mpr (claim (Paths Four) (Paths.lift staircase) full)
    (empty _ staircase_empty)

end Arche.Lessons.Next.N6Match.Circle
