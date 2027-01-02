import Arche.Lessons.Next.N8Choice.Climb
import Mathlib.Order.Preorder.Chain

/-!
# What one choice function gives

Two rules for the climb, both made from one given choice function `c`.
-/

namespace Arche.Lessons.Next.N8Choice.OneFunction

open Climb

variable {X : Type*}

/-- `c` is a choice function on the non-empty subsets of `X`. -/
def IsChoice (c : {A : Set X // A.Nonempty} → X) : Prop := ∀ A, c A ∈ A.1

open Classical in
/-- The rule of what-is-left, Step 1: `f A = c (X \ A)` for `A ≠ X`, and `f X = c X`. -/
noncomputable def ruleA [Nonempty X] (c : {A : Set X // A.Nonempty} → X) (A : Set X) : X :=
  if h : (Aᶜ).Nonempty then c ⟨Aᶜ, h⟩ else c ⟨Set.univ, Set.univ_nonempty⟩

/-- what-is-left, Step 1: a well-ordering of `X` in which `x` is chosen from all that do not come before it. -/
theorem partA [Nonempty X] {c : {A : Set X // A.Nonempty} → X} (hc : IsChoice c) :
    ∃ r, WellOrders Set.univ r ∧ ∀ x, ∃ h : ({y | ¬ r y x} : Set X).Nonempty,
      c ⟨{y | ¬ r y x}, h⟩ = x := by
  obtain ⟨⟨W, r⟩, ⟨hw, hs, hb⟩, -⟩ := (climb (ruleA c)).1
  have hW : W = Set.univ := by
    by_contra hne
    have hn : (Wᶜ).Nonempty := Set.nonempty_compl.mpr hne
    have : ruleA c W ∈ Wᶜ := by
      rw [ruleA, dite_eq_left hn]; exact hc ⟨Wᶜ, hn⟩
    exact this hb
  subst hW
  refine ⟨r, hw, fun x => ?_⟩
  have hn : ((below r x)ᶜ).Nonempty := ⟨x, hw.irrefl x⟩
  refine ⟨hn, ?_⟩
  have h := hs x trivial
  rw [ruleA, dite_eq_left hn] at h
  exact h

/-- The set `A⁺` of all elements that are larger than every element of `A`. -/
def above [PartialOrder X] (A : Set X) : Set X := {y | ∀ a ∈ A, a < y}

open Classical in
/-- The rule of one-function, Step 1: `f A` is chosen from `A⁺` if this is not empty, and is `c X` otherwise. -/
noncomputable def ruleB [Nonempty X] [PartialOrder X] (c : {A : Set X // A.Nonempty} → X)
    (A : Set X) : X :=
  if h : (above A).Nonempty then c ⟨above A, h⟩ else c ⟨Set.univ, Set.univ_nonempty⟩

theorem ruleB_empty [Nonempty X] [PartialOrder X] (c : {A : Set X // A.Nonempty} → X) :
    ruleB c ∅ = c ⟨Set.univ, Set.univ_nonempty⟩ := by
  have h : above (∅ : Set X) = Set.univ := Set.eq_univ_of_forall fun y a ha => ha.elim
  unfold ruleB
  split_ifs
  · congr 2
  · rfl

/-- one-function, Step 1: in the climb each element is larger, for `≤`, than all earlier ones. -/
theorem climb_lt [Nonempty X] [PartialOrder X] {c : {A : Set X // A.Nonempty} → X}
    (hc : IsChoice c) {W : Set X} {r : X → X → Prop} (hw : WellOrders W r)
    (hs : ∀ x ∈ W, ruleB c (below r x) = x) (hb : ruleB c W ∈ W) {x y : X} (h : r y x) :
    y < x := by
  have hx : x ∈ W := (hw.mem _ _ h).2
  -- `c X` is the first element of `W`, so `x` is different from it
  obtain ⟨-, hfirst⟩ := (climb (ruleB c)).2 W r hw hs hb
  have hne : x ≠ c ⟨Set.univ, Set.univ_nonempty⟩ := by
    rw [← ruleB_empty c]
    rintro rfl
    rcases hfirst y (hw.mem _ _ h).1 with h1 | h1
    · rw [← h1] at h; exact hw.irrefl _ h
    · exact hw.irrefl _ (hw.trans _ _ _ h h1)
  have hsx := hs x hx
  by_cases hn : (above (below r x)).Nonempty
  · rw [ruleB, dite_eq_left hn] at hsx
    have := hc ⟨above (below r x), hn⟩
    rw [hsx] at this
    exact this y h
  · rw [ruleB, dite_eq_right hn] at hsx
    exact absurd hsx.symm hne

/-- one-function, Steps 1 and 2: if every chain has an upper bound, there is a maximal element. -/
theorem partB [Nonempty X] [PartialOrder X] {c : {A : Set X // A.Nonempty} → X}
    (hc : IsChoice c) (hchain : ∀ C : Set X, IsChain (· ≤ ·) C → ∃ u, ∀ a ∈ C, a ≤ u) :
    ∃ m : X, ∀ y, ¬ m < y := by
  obtain ⟨⟨W, r⟩, ⟨hw, hs, hb⟩, -⟩ := (climb (ruleB c)).1
  have hW : IsChain (· ≤ ·) W := by
    intro x hx y hy hxy
    rcases hw.total x hx y hy with h | h | h
    · exact Or.inl (climb_lt hc hw hs hb h).le
    · exact absurd h hxy
    · exact Or.inr (climb_lt hc hw hs hb h).le
  obtain ⟨u, hu⟩ := hchain W hW
  refine ⟨u, fun y hy => ?_⟩
  have hn : (above W).Nonempty := ⟨y, fun a ha => (hu a ha).trans_lt hy⟩
  have hf : ruleB c W ∈ above W := by
    rw [ruleB, dite_eq_left hn]; exact hc ⟨above W, hn⟩
  exact lt_irrefl _ (hf _ hb)

/-- With the axiom of choice there is a choice function on the non-empty subsets of every set. -/
theorem exists_choice (X : Type*) : ∃ c : {A : Set X // A.Nonempty} → X, IsChoice c :=
  ⟨fun A => A.2.choose, fun A => A.2.choose_spec⟩

/-- **set.choice.what-is-left.proof**: one choice function `c` on a non-empty set gives a
well-ordering in which each `x` is chosen from all that do not come before it. Then, with the axiom
of choice: such a `c` exists on every set, and every set can be well-ordered. -/
theorem what_is_left (X : Type*) :
    (∀ [Nonempty X] (c : {A : Set X // A.Nonempty} → X), IsChoice c →
      ∃ r, WellOrders Set.univ r ∧ ∀ x, ∃ h : ({y | ¬ r y x} : Set X).Nonempty,
        c ⟨{y | ¬ r y x}, h⟩ = x) ∧
    (∃ c : {A : Set X // A.Nonempty} → X, IsChoice c) ∧
    (∃ r : X → X → Prop, WellOrders Set.univ r) := by
  refine ⟨fun c hc => partA hc, exists_choice X, ?_⟩
  obtain ⟨c, hc⟩ := exists_choice X
  rcases isEmpty_or_nonempty X with he | hne
  · exact ⟨fun _ _ => False, fun _ _ h => h.elim, fun _ h => h, fun _ _ _ h _ => h,
      fun x => he.elim x, fun _ _ hn => he.elim hn.some⟩
  · obtain ⟨r, hr, -⟩ := partA hc
    exact ⟨r, hr⟩

/-- **set.choice.one-function.proof**: one choice function `c` on a non-empty partially ordered set
whose chains are bounded gives a maximal element. Then, with the axiom of choice, Zorn's lemma. -/
theorem one_function (X : Type*) [Nonempty X] [PartialOrder X]
    (hchain : ∀ C : Set X, IsChain (· ≤ ·) C → ∃ u, ∀ a ∈ C, a ≤ u) :
    (∀ c : {A : Set X // A.Nonempty} → X, IsChoice c → ∃ m : X, ∀ y, ¬ m < y) ∧
    (∃ c : {A : Set X // A.Nonempty} → X, IsChoice c) ∧ ∃ m : X, ∀ y, ¬ m < y := by
  obtain ⟨c, hc⟩ := exists_choice X
  exact ⟨fun c hc => partB hc hchain, ⟨c, hc⟩, partB hc hchain⟩

end Arche.Lessons.Next.N8Choice.OneFunction
