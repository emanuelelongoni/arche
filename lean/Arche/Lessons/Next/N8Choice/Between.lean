import Arche.Lessons.Next.N8Choice.Principles

/-! `set.choice.between`: choice gives dependent choice, and dependent choice gives countable
choice. The proofs in this file do not use Lean's own axiom of choice: `#print axioms` does not
list `Classical.choice`. For this reason some steps are written out as terms. -/

namespace Arche.Lessons.Next.N8Choice.Between

open Principles

universe u

/-- Step 1. The sequence `x₀`, `x_{n+1} = c({y : x_n R y})`. -/
def walk {X : Type u} (R : X → X → Prop) (hR : ∀ x, {y | R x y}.Nonempty)
    (c : {A : Set X // A.Nonempty} → X) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => c ⟨{y | R (walk R hR c x₀ n) y}, hR _⟩

/-- Step 1, part (a), for one set `X` with a choice function `c` on its non-empty subsets. -/
theorem part_a {X : Type u} (R : X → X → Prop) (hX : Nonempty X) (hR : ∀ x, ∃ y, R x y)
    (c : {A : Set X // A.Nonempty} → X) (hc : ∀ A, c A ∈ A.1) :
    ∃ x : ℕ → X, ∀ n, R (x n) (x (n + 1)) := by
  obtain ⟨x₀⟩ := hX
  exact ⟨walk R hR c x₀, fun n => hc ⟨{y | R (walk R hR c x₀ n) y}, hR _⟩⟩

/-- Step 1. The axiom of choice gives such a function `c`, and so dependent choice. -/
theorem dependent_of_choice (ac : AxiomOfChoice.{u}) : DependentChoice.{u} := by
  intro X R hX hR
  obtain ⟨c⟩ := ac {A : Set X // A.Nonempty} (fun A => {x : X // x ∈ A.1})
    (fun A => A.2.elim fun x hx => ⟨⟨x, hx⟩⟩)
  exact part_a R hX hR (fun A => (c A).1) (fun A => (c A).2)

/-- Step 2. The set `T` of finite lists `(x₀, …, x_{k-1})` with `x_j ∈ X_j`. -/
def Lists (X : ℕ → Type u) : Type u := Σ k : ℕ, ∀ j, j < k → X j

/-- Step 2. `s R t`: the list `t` is `s` with one more entry at the end. -/
def Longer {X : ℕ → Type u} (s t : Lists X) : Prop :=
  t.1 = s.1 + 1 ∧ ∀ j (h : j < s.1) (h' : j < t.1), t.2 j h' = s.2 j h

/-- The list `s` with the entry `y` at the end. -/
def add {X : ℕ → Type u} (s : Lists X) (y : X s.1) : Lists X :=
  ⟨s.1 + 1, fun j hj => if h : j < s.1 then s.2 j h else
    (Nat.le_antisymm (Nat.le_of_not_lt h) (Nat.le_of_lt_succ hj)) ▸ y⟩

/-- Step 2. Every list can be continued. -/
lemma exists_longer {X : ℕ → Type u} (hX : ∀ n, Nonempty (X n)) (s : Lists X) :
    ∃ t, Longer s t := by
  obtain ⟨y⟩ := hX s.1
  exact ⟨add s y, rfl, fun j h _ => dite_eq_left h⟩

/-- Step 2. In a sequence of longer and longer lists, `t_m` has at least `m` entries. -/
lemma le_length {X : ℕ → Type u} {t : ℕ → Lists X} (ht : ∀ n, Longer (t n) (t (n + 1))) :
    ∀ m, m ≤ (t m).1
  | 0 => Nat.zero_le _
  | m + 1 => (ht m).1 ▸ Nat.succ_le_succ (le_length ht m)

/-- Step 2. Later lists have the same entries at the places of earlier ones. -/
lemma same_entries {X : ℕ → Type u} {t : ℕ → Lists X} (ht : ∀ n, Longer (t n) (t (n + 1)))
    (m : ℕ) (j : ℕ) (h : j < (t m).1) :
    ∀ d, ∃ h' : j < (t (m + d)).1, (t (m + d)).2 j h' = (t m).2 j h
  | 0 => ⟨h, rfl⟩
  | d + 1 => by
    obtain ⟨h', e⟩ := same_entries ht m j h d
    have h'' : j < (t (m + d + 1)).1 := (ht (m + d)).1 ▸ Nat.lt_succ_of_lt h'
    exact ⟨h'', ((ht (m + d)).2 j h' h'').trans e⟩

/-- Step 2. All these lists are beginnings of one endless sequence. -/
lemma one_sequence {X : ℕ → Type u} {t : ℕ → Lists X} (ht : ∀ n, Longer (t n) (t (n + 1))) :
    ∃ x : ∀ n, X n, ∀ m j (h : j < (t m).1), (t m).2 j h = x j := by
  refine ⟨fun n => (t (n + 1)).2 n (le_length ht (n + 1)), fun m j h => ?_⟩
  rcases Nat.le_total m (j + 1) with hm | hm
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨h', e⟩ := same_entries ht m j h d
    have key : ∀ n (hn : n = m + d) (h₁ : j < (t n).1), (t n).2 j h₁ = (t m).2 j h := by
      rintro n rfl h₁
      exact e
    exact (key _ hd _).symm
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨h', e⟩ := same_entries ht (j + 1) j (le_length ht (j + 1)) d
    subst hd
    exact e

/-- Step 2, part (b). -/
theorem countable_of_dependent (dc : DependentChoice.{u}) : CountableChoice.{u} := by
  intro X hX
  obtain ⟨t, ht⟩ := dc (Lists X) Longer ⟨⟨0, fun j h => absurd h (Nat.not_lt_zero j)⟩⟩
    (exists_longer hX)
  obtain ⟨x, -⟩ := one_sequence ht
  exact ⟨x⟩

/-- `set.choice.between.proof`. Part (a) for one set with a choice function on its non-empty
subsets, its consequence for the axioms, and part (b). -/
theorem between :
    (∀ (X : Type u) (R : X → X → Prop), Nonempty X → (∀ x, ∃ y, R x y) →
      (∃ c : {A : Set X // A.Nonempty} → X, ∀ A, c A ∈ A.1) →
      ∃ x : ℕ → X, ∀ n, R (x n) (x (n + 1))) ∧
    (AxiomOfChoice.{u} → DependentChoice.{u}) ∧
    (DependentChoice.{u} → CountableChoice.{u}) :=
  ⟨fun _ R hX hR ⟨c, hc⟩ => part_a R hX hR c hc, dependent_of_choice, countable_of_dependent⟩

end Arche.Lessons.Next.N8Choice.Between
