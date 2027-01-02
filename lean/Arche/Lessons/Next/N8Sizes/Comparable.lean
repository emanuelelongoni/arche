import Arche.Lessons.InfiniteSets.Hartogs
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-!
# That any two sets can be compared is the axiom of choice

`set.match.comparable.proof`: a matching that cannot be continued, and a set too long to fit.

Each of the two statements is written down as a proposition about all sets of one universe. The
implications of the prose are proved from their hypotheses; only the cited step from choice to Zorn's
lemma is Mathlib's theorem, which does not use its hypothesis. The logic of Lean contains the axiom of
choice, so a proof in Lean cannot show that an implication needs no choice.
-/

namespace Arche.Lessons.Next.N8Sizes.Comparable

universe u

/-- (a) The axiom of choice: a family of nonempty sets has a choice function. The sets are given as
subsets of one set, for example of their union. -/
def Choice : Prop :=
  ∀ (I U : Type u) (X : I → Set U), (∀ i, (X i).Nonempty) → ∃ f : I → U, ∀ i, f i ∈ X i

/-- (b) Of any two sets one has an injective map into the other. -/
def AllComparable : Prop :=
  ∀ X Y : Type u, (∃ f : X → Y, Function.Injective f) ∨ ∃ f : Y → X, Function.Injective f

/-- Zorn's lemma, as a statement about all ordered sets. -/
def Zorn : Prop :=
  ∀ (P : Type u) [PartialOrder P] [Nonempty P],
    (∀ c : Set P, IsChain (· ≤ ·) c → ∃ b, ∀ a ∈ c, a ≤ b) → ∃ m : P, ∀ a, m ≤ a → a = m

/-- Every set can be well-ordered. -/
def WellOrdering : Prop :=
  ∀ X : Type u, ∃ r : X → X → Prop, IsWellOrder X r

variable {X Y : Type u}

/-! ### Step 1: from choosing to comparing -/

/-- A partial matching: a set of pairs in which no `x` and no `y` occurs twice. -/
def IsMatching (g : Set (X × Y)) : Prop :=
  ∀ p ∈ g, ∀ q ∈ g, (p.1 = q.1 → p = q) ∧ (p.2 = q.2 → p = q)

theorem empty_matching : IsMatching (∅ : Set (X × Y)) := fun _ h => h.elim

/-- The union of a chain of partial matchings is one: two of its pairs lie in one member. -/
theorem union_matching {c : Set (Set (X × Y))} (hc : IsChain (· ⊆ ·) c)
    (h : ∀ g ∈ c, IsMatching g) : IsMatching (⋃₀ c) := by
  rintro p ⟨g, hg, hp⟩ q ⟨k, hk, hq⟩
  rcases hc.total hg hk with hs | hs
  · exact h k hk p (hs hp) q hq
  · exact h g hg p hp q (hs hq)

/-- If `x` and `y` do not occur in `g`, the pair `(x, y)` can be added. -/
theorem add_pair {g : Set (X × Y)} (hg : IsMatching g) {x : X} {y : Y}
    (hx : ∀ p ∈ g, p.1 ≠ x) (hy : ∀ p ∈ g, p.2 ≠ y) : IsMatching (insert (x, y) g) := by
  rintro p (rfl | hp) q (rfl | hq)
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun e => (hx q hq e.symm).elim, fun e => (hy q hq e.symm).elim⟩
  · exact ⟨fun e => (hx p hp e).elim, fun e => (hy p hp e).elim⟩
  · exact hg p hp q hq

/-- Zorn's lemma gives a partial matching that is contained in no other. -/
theorem maximal_matching (zorn : Zorn.{u}) (X Y : Type u) :
    ∃ g : Set (X × Y), IsMatching g ∧ ∀ k, IsMatching k → g ⊆ k → k = g := by
  have : Nonempty {g : Set (X × Y) // IsMatching g} := ⟨⟨∅, empty_matching⟩⟩
  obtain ⟨m, hm⟩ := zorn {g : Set (X × Y) // IsMatching g} (by
    intro c hc
    have hc' : IsChain (· ⊆ ·) (Subtype.val '' c) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hc ha hb (fun e => hab (congrArg _ e))
    refine ⟨⟨⋃₀ (Subtype.val '' c), union_matching hc' ?_⟩, fun a ha => ?_⟩
    · rintro _ ⟨a, -, rfl⟩
      exact a.2
    · exact Set.subset_sUnion_of_mem (Set.mem_image_of_mem _ ha))
  exact ⟨m.1, m.2, fun k hk hs => congrArg Subtype.val (hm ⟨k, hk⟩ hs)⟩

/-- Step 1 from Zorn's lemma. All `x` occur in the maximal matching, or all `y` occur. In the first
case it is an injective map `X → Y`, in the second, read backwards, an injective map `Y → X`. -/
theorem comparable_of_zorn (zorn : Zorn.{u}) : AllComparable.{u} := by
  intro X Y
  obtain ⟨g, hg, hmax⟩ := maximal_matching zorn X Y
  have occur : (∀ x, ∃ y, (x, y) ∈ g) ∨ ∀ y, ∃ x, (x, y) ∈ g := by
    by_contra! hn
    obtain ⟨⟨x, hx⟩, y, hy⟩ := hn
    have hx' : ∀ p ∈ g, p.1 ≠ x := by
      rintro ⟨a, b⟩ hp rfl
      exact hx b hp
    have hy' : ∀ p ∈ g, p.2 ≠ y := by
      rintro ⟨a, b⟩ hp rfl
      exact hy a hp
    have := hmax _ (add_pair hg hx' hy') (Set.subset_insert _ _)
    exact hx y (this ▸ Set.mem_insert _ _)
  -- the value is determined by the matching: nothing is chosen in the two lines `choose`
  rcases occur with h | h
  · left
    choose f hf using h
    exact ⟨f, fun a b e => congrArg Prod.fst ((hg _ (hf a) _ (hf b)).2 e)⟩
  · right
    choose f hf using h
    exact ⟨f, fun a b e => congrArg Prod.snd ((hg _ (hf a) _ (hf b)).1 e)⟩

/-- The cited equivalence of the axiom of choice with Zorn's lemma, in the direction used here. The
proof is Mathlib's, where choice belongs to the logic. -/
theorem zorn_of_choice (_ : Choice.{u}) : Zorn.{u} := by
  intro P _ _ h
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := P) fun c hc _ => by
    obtain ⟨b, hb⟩ := h c hc
    exact ⟨b, fun a ha => hb a ha⟩
  exact ⟨m, fun a ha => le_antisymm (hm ha) ha⟩

/-! ### Step 2: from comparing to choosing -/

/-- The cited part of Hartogs' theorem. A well-ordered set `W` without an injective map into `X` can
only be compared with `X` by an injective map `X → W`, which carries the order back. -/
theorem wellOrdering_of_comparable (h : AllComparable.{u}) : WellOrdering.{u} := by
  intro X
  obtain ⟨W, r, hr, hno⟩ := InfiniteSets.Hartogs.hartogs X
  rcases h X W with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact ⟨_, hf.isWellOrder r⟩
  · exact (hno.false ⟨f, hf⟩).elim

/-- One well-ordering of the union of all sets, and then the least element of each set. The least
element is determined by the order, so the rule makes no further choice. -/
theorem choice_of_wellOrdering (h : WellOrdering.{u}) : Choice.{u} := by
  intro I U X hX
  obtain ⟨r, hr⟩ := h (⋃ i, X i : Set U)
  have least : ∀ i, ∃! a : (⋃ i, X i : Set U), (a : U) ∈ X i ∧
      ∀ b : (⋃ i, X i : Set U), (b : U) ∈ X i → ¬ r b a := by
    intro i
    obtain ⟨x, hx⟩ := hX i
    obtain ⟨a, ha, hmin⟩ := hr.wf.has_min {a : (⋃ i, X i : Set U) | (a : U) ∈ X i}
      ⟨⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩⟩, hx⟩
    refine ⟨a, ⟨ha, hmin⟩, ?_⟩
    rintro b ⟨hb, hbmin⟩
    rcases trichotomous_of r a b with h | h | h
    · exact (hbmin a ha h).elim
    · exact h.symm
    · exact (hmin b hb h).elim
  exact ⟨fun i => (least i).choose, fun i => (least i).choose_spec.1.1⟩

/-- `set.match.comparable.proof`. The axiom of choice and the statement that any two sets can be
compared imply each other. The steps are listed with their real hypotheses: Zorn's lemma gives a
maximal matching and so the comparison, the comparison gives well-orderings by Hartogs' set, and
well-orderings give least elements and so the choice. -/
theorem comparable :
    (Choice.{u} ↔ AllComparable.{u}) ∧
    (Zorn.{u} → AllComparable.{u}) ∧
    (AllComparable.{u} → WellOrdering.{u}) ∧
    (WellOrdering.{u} → Choice.{u}) :=
  ⟨⟨fun h => comparable_of_zorn (zorn_of_choice h),
    fun h => choice_of_wellOrdering (wellOrdering_of_comparable h)⟩,
    comparable_of_zorn, wellOrdering_of_comparable, choice_of_wellOrdering⟩

end Arche.Lessons.Next.N8Sizes.Comparable
