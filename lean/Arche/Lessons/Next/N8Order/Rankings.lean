import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-! `set.order.rankings.proof`: one decision and all that follows from it.

An order is given by its relation `le`, so that several orders on one set can be compared. A ranking is
given by its relation "equal to or before". Mathlib's `extend_partialOrder`, which is part (a), is not
used. -/

namespace Arche.Lessons.Next.N8Order.Rankings

universe u

variable {X : Type u}

/-- A ranking of the ordered set `(X, le)`: a total order on `X` that contains `le`. Here `r x y` means
that `x` is equal to `y` or comes before `y`. -/
structure IsRanking (le r : X → X → Prop) : Prop where
  total : IsLinearOrder X r
  contains : ∀ x y, le x y → r x y

/-- `x` comes before `y` in the ranking `r`. -/
def Before (r : X → X → Prop) (x y : X) : Prop := r x y ∧ x ≠ y

/-- In a ranking, `y` comes before `x` exactly when `x` is neither equal to `y` nor before it. -/
lemma IsRanking.before_iff {le r : X → X → Prop} (h : IsRanking le r) (x y : X) :
    Before r y x ↔ ¬ r x y := by
  have := h.total
  constructor
  · rintro ⟨h1, h2⟩ h3
    exact h2 (antisymm_of r h1 h3)
  · intro h1
    exact ⟨(total_of r x y).resolve_left h1, by rintro rfl; exact h1 (refl_of r _)⟩

/-! ### Step 1: one new pair -/

/-- The order `≤'`: the decision `b` before `a` with its consequences. -/
def Decide (le : X → X → Prop) (a b : X) (x y : X) : Prop := le x y ∨ (le x b ∧ le a y)

/-- Step 1. If `a` and `b` are incomparable, `≤'` is a partial order. -/
lemma decide_order {le : X → X → Prop} (h : IsPartialOrder X le) {a b : X} (hab : ¬ le a b) :
    IsPartialOrder X (Decide le a b) where
  refl x := .inl (refl_of le x)
  trans x y z := by
    rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · exact .inl (trans_of le h1 h3)
    · exact .inr ⟨trans_of le h1 h3, h4⟩
    · exact .inr ⟨h1, trans_of le h2 h3⟩
    · exact absurd (trans_of le h2 h3) hab      -- both cannot be new
  antisymm x y := by
    rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · exact antisymm_of le h1 h3
    · exact absurd (trans_of le h4 (trans_of le h1 h3)) hab
    · exact absurd (trans_of le h2 (trans_of le h3 h1)) hab
    · exact absurd (trans_of le h2 h3) hab

lemma decide_contains (le : X → X → Prop) (a b : X) : ∀ x y, le x y → Decide le a b x y :=
  fun _ _ => .inl

lemma decide_new {le : X → X → Prop} (h : IsPartialOrder X le) (a b : X) : Decide le a b b a :=
  .inr ⟨refl_of le b, refl_of le a⟩

/-! ### Step 2: a largest order -/

/-- The union of a nonempty chain of partial orders is a partial order: the pairs of which an axiom
speaks lie together in one member of the chain. -/
lemma union_order {c : Set (X → X → Prop)} (hc : IsChain (· ≤ ·) c) (ne : c.Nonempty)
    (h : ∀ r ∈ c, IsPartialOrder X r) : IsPartialOrder X (fun x y => ∃ r ∈ c, r x y) := by
  have two : ∀ {x y z w}, (∃ r ∈ c, r x y) → (∃ r ∈ c, r z w) → ∃ r ∈ c, r x y ∧ r z w := by
    rintro x y z w ⟨r, hr, h1⟩ ⟨s, hs, h2⟩
    rcases hc.total hr hs with l | l
    · exact ⟨s, hs, l _ _ h1, h2⟩
    · exact ⟨r, hr, h1, l _ _ h2⟩
  refine { refl := fun x => ?_, trans := fun x y z h1 h2 => ?_, antisymm := fun x y h1 h2 => ?_ }
  · obtain ⟨r, hr⟩ := ne
    have := h r hr
    exact ⟨r, hr, refl_of r x⟩
  · obtain ⟨r, hr, h3, h4⟩ := two h1 h2
    have := h r hr
    exact ⟨r, hr, trans_of r h3 h4⟩
  · obtain ⟨r, hr, h3, h4⟩ := two h1 h2
    have := h r hr
    exact antisymm_of r h3 h4

/-- An order that contains `le` and that no partial order properly contains is a ranking: by Step 1 no
two elements are incomparable in it. -/
lemma ranking_of_maximal {le m : X → X → Prop} (hm : IsPartialOrder X m) (hle : ∀ x y, le x y → m x y)
    (hmax : ∀ r, IsPartialOrder X r → (∀ x y, m x y → r x y) → ∀ x y, r x y → m x y) :
    IsRanking le m := by
  have tot : ∀ a b, m a b ∨ m b a := by
    intro a b
    by_contra hn
    rw [not_or] at hn
    exact hn.2 (hmax _ (decide_order hm hn.1) (decide_contains m a b) _ _ (decide_new hm a b))
  exact ⟨{ hm with total := tot }, hle⟩

/-- Step 2, statement (a): every partial order is contained in a total order, by Zorn's lemma. -/
theorem exists_ranking {le : X → X → Prop} (h : IsPartialOrder X le) : ∃ r, IsRanking le r := by
  obtain ⟨m, hle, hm⟩ := zorn_le_nonempty₀ {r : X → X → Prop | IsPartialOrder X r}
    (fun c hs hc r hr => ⟨fun x y => ∃ r ∈ c, r x y, union_order hc ⟨r, hr⟩ hs,
      fun s hs x y hxy => ⟨s, hs, hxy⟩⟩) le h
  exact ⟨m, ranking_of_maximal hm.prop hle fun r hr hmr => hm.le_of_ge hr hmr⟩

/-- Step 2 for a finite set, without Zorn's lemma: Step 1 is applied as long as there are incomparable
elements, and each time the number of pairs outside the order becomes smaller. -/
theorem exists_ranking_finite [Finite X] {le : X → X → Prop} (h : IsPartialOrder X le) :
    ∃ r, IsRanking le r := by
  induction hn : {p : X × X | ¬ le p.1 p.2}.ncard using Nat.strong_induction_on generalizing le with
  | _ n ih =>
    by_cases tot : ∀ a b, le a b ∨ le b a
    · exact ⟨le, { h with total := tot }, fun _ _ => id⟩
    · push Not at tot
      obtain ⟨a, b, hab, hba⟩ := tot
      have fewer : {p : X × X | ¬ Decide le a b p.1 p.2}.ncard < n := by
        rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun p hp hl => hp (.inl hl), fun hs => ?_⟩ (Set.toFinite _)
        exact hs (a := (b, a)) hba (decide_new h a b)
      obtain ⟨r, hr⟩ := ih _ fewer (decide_order h hab) rfl
      exact ⟨r, hr.total, fun x y hxy => hr.contains x y (.inl hxy)⟩

/-! ### Step 3: the three statements -/

/-- (b) If `x ≤ y` is false, there is a ranking in which `y` comes before `x`. -/
theorem exists_ranking_before {le : X → X → Prop} (h : IsPartialOrder X le) {x y : X}
    (hxy : ¬ le x y) : ∃ r, IsRanking le r ∧ Before r y x := by
  have ne : y ≠ x := by rintro rfl; exact hxy (refl_of le _)
  by_cases hyx : le y x
  · obtain ⟨r, hr⟩ := exists_ranking h
    exact ⟨r, hr, hr.contains _ _ hyx, ne⟩
  · obtain ⟨r, hr⟩ := exists_ranking (decide_order h hxy)
    exact ⟨r, ⟨hr.total, fun a b hab => hr.contains a b (.inl hab)⟩,
      hr.contains _ _ (decide_new h x y), ne⟩

/-- `set.order.rankings.proof`. (a) Every partially ordered set has a ranking. (b) If `x ≤ y` is false,
there is a ranking in which `y` comes before `x`. (c) `x ≤ y` holds if and only if `x` is equal to `y`
or comes before `y` in all rankings. -/
theorem rankings {le : X → X → Prop} (h : IsPartialOrder X le) :
    (∃ r, IsRanking le r) ∧
    (∀ x y, ¬ le x y → ∃ r, IsRanking le r ∧ Before r y x) ∧
    (∀ x y, le x y ↔ x = y ∨ ∀ r, IsRanking le r → Before r x y) := by
  refine ⟨exists_ranking h, fun x y => exists_ranking_before h, fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · by_cases e : x = y
    · exact .inl e
    · exact .inr fun r hr => ⟨hr.contains _ _ hxy, e⟩
  · rintro (rfl | all)
    · exact refl_of le _
    · by_contra hxy
      obtain ⟨r, hr, hyx⟩ := exists_ranking_before h hxy
      exact (hr.before_iff x y).mp hyx (all r hr).1

end Arche.Lessons.Next.N8Order.Rankings
