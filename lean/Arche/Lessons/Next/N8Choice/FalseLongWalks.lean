import Arche.Lessons.Next.N8Choice.Principles
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! `set.choice.false-long-walks`: walks of every length do not give an endless walk. -/

namespace Arche.Lessons.Next.N8Choice.FalseLongWalks

open Principles

universe u

/-- There is a walk with `n` steps that begins at `a`. -/
def HasWalk {X : Type u} (R : X → X → Prop) (a : X) (n : ℕ) : Prop :=
  ∃ x : Fin (n + 1) → X, x 0 = a ∧ ∀ i : Fin n, R (x i.castSucc) (x i.succ)

/-- There is an endless walk that begins at `a`. -/
def HasEndless {X : Type u} (R : X → X → Prop) (a : X) : Prop :=
  ∃ x : ℕ → X, x 0 = a ∧ ∀ n, R (x n) (x (n + 1))

/-- Step 1. The point `a` (here `none`) and all pairs `(n, k)` with `1 ≤ k ≤ n`. -/
abbrev Town : Type := Option {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1}

/-- Step 1. The streets `a → (n, 1)` and `(n, k) → (n, k + 1)`, and no others. -/
def Street : Town → Town → Prop
  | none, some q => q.1.2 = 1
  | some p, some q => q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 + 1
  | _, none => False

/-- Step 1. The walk `a, (n, 1), (n, 2), …, (n, n)` has `n` steps. -/
lemma long_walk (n : ℕ) : HasWalk Street none n := by
  refine ⟨fun i => if h : 1 ≤ i.1 then some ⟨(n, i.1), h, by have := i.2; dsimp; omega⟩ else none,
    by simp, fun i => ?_⟩
  by_cases h : 1 ≤ i.1
  · simp [Street, h]
  · have : i.1 = 0 := by omega
    simp [Street, this]

/-- Step 1. A walk that has entered the branch `n` at the first step is at `(n, k)` after `k`
steps. -/
lemma in_branch {x : ℕ → Town} (hx : ∀ n, Street (x n) (x (n + 1)))
    {p : {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1}} (hp : x 1 = some p) (h1 : p.1.2 = 1) (k : ℕ) :
    ∃ q, x (k + 1) = some q ∧ q.1.1 = p.1.1 ∧ q.1.2 = k + 1 := by
  induction k with
  | zero => exact ⟨p, hp, rfl, h1⟩
  | succ k ih =>
    obtain ⟨q, hq, h, h'⟩ := ih
    have hs := hx (k + 1)
    rw [hq] at hs
    match hr : x (k + 1 + 1), hs with
    | none, hs => exact hs.elim
    | some r, hs => exact ⟨r, rfl, hs.1.trans h, by rw [hs.2, h']⟩

/-- Step 1. No walk from `a` is endless: after `n` steps it is at the end of its branch. -/
lemma no_endless : ¬ HasEndless Street none := by
  rintro ⟨x, h0, hx⟩
  have hs := hx 0
  rw [h0] at hs
  match hp : x (0 + 1), hs with
  | none, hs => exact hs.elim
  | some p, hs =>
    obtain ⟨q, -, h, h'⟩ := in_branch hx hp hs p.1.1
    have := q.2.2
    omega

/-- Step 2. If there are no dead ends, induction gives a walk of each length. -/
lemma walks_of_no_dead_end {X : Type u} {R : X → X → Prop} (hR : ∀ x, ∃ y, R x y) (n : ℕ) :
    ∀ a, HasWalk R a n := by
  induction n with
  | zero => exact fun a => ⟨fun _ => a, rfl, fun i => i.elim0⟩
  | succ n ih =>
    intro a
    obtain ⟨b, hb⟩ := hR a
    obtain ⟨x, h0, hx⟩ := ih b
    refine ⟨Fin.cons a x, rfl, fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [h0] using hb
    · simpa [← Fin.succ_castSucc] using hx i

/-- Step 2. A walk that begins later is continued backwards along a finite walk from `a`. -/
lemma prepend {X : Type u} {R : X → X → Prop} {a b : X} (h : Relation.ReflTransGen R a b)
    (hb : HasEndless R b) : HasEndless R a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | @head a c hac _ ih =>
    obtain ⟨x, h0, hx⟩ := ih
    refine ⟨fun n => match n with | 0 => a | n + 1 => x n, rfl, fun n => ?_⟩
    cases n with
    | zero =>
      change R a (x 0)
      rw [h0]
      exact hac
    | succ n => exact hx n

/-- Step 2. That a relation without dead ends has an endless walk from each point is what the
axiom of dependent choice says. -/
lemma endless_iff : DependentChoice.{u} ↔
    ∀ (X : Type u) (R : X → X → Prop) (a : X), (∀ x, ∃ y, R x y) → HasEndless R a := by
  constructor
  · intro dc X R a hR
    obtain ⟨x, hx⟩ := dc {b // Relation.ReflTransGen R a b} (fun b c => R b.1 c.1)
      ⟨⟨a, .refl⟩⟩ (fun b => (hR b.1).elim fun c hc => ⟨⟨c, b.2.tail hc⟩, hc⟩)
    exact prepend (x 0).2 ⟨fun n => (x n).1, rfl, hx⟩
  · rintro h X R ⟨a⟩ hR
    obtain ⟨x, -, hx⟩ := h X R a hR
    exact ⟨x, hx⟩

/-- `set.choice.false-long-walks.witness`. The town with a dead end of every length has walks of
every length from `a` and no endless one, so the claim is false; and what is true of the claim for
relations without dead ends. -/
theorem false_long_walks :
    ((∀ n, HasWalk Street none n) ∧ ¬ HasEndless Street none) ∧
    (¬ ∀ (X : Type) (R : X → X → Prop) (a : X), (∀ n, HasWalk R a n) → HasEndless R a) ∧
    (∀ (X : Type u) (R : X → X → Prop) (a : X), (∀ x, ∃ y, R x y) → ∀ n, HasWalk R a n) ∧
    (DependentChoice.{u} ↔
      ∀ (X : Type u) (R : X → X → Prop) (a : X), (∀ x, ∃ y, R x y) → HasEndless R a) :=
  ⟨⟨long_walk, no_endless⟩, fun h => no_endless (h Town Street none long_walk),
    fun _ _ a hR n => walks_of_no_dead_end hR n a, endless_iff⟩

end Arche.Lessons.Next.N8Choice.FalseLongWalks
