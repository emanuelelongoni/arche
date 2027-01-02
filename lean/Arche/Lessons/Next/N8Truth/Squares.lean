import Arche.Lessons.Next.N8Truth.RulesOnly
import Mathlib.Tactic

/-!
# Different squares and many squares

Certificate for `logic.truth.false-finite-truth.witness`. The language of groups and the axioms of groups
are those of `RulesOnly`, without constants for generators.
-/

namespace Arche.Lessons.Next.N8Truth.Squares

open Arche.Lessons.First.W1Sentences Syntax Rules Lists RulesOnly

universe w

/-- The language of groups: `1`, products and inverses. -/
abbrev G₀ : Language.{0, 0} := Grp Empty

/-- A group as a structure for the language of groups. -/
def group (G : Type w) [Group G] : Str G₀ G := grpStr Empty.elim

/-- The axioms of groups. -/
abbrev axioms : Set (Formula G₀) := groupLaws Empty

/-- "If `x · x = y · y` implies `x = y` for all `x, y`, then for every `x` there is `y` with
`y · y = x`"; `x` and `y` are the variables number `0` and `1`. -/
def squares : Formula G₀ :=
  (Formula.all 0 (.all 1 ((Formula.eq (mul (.var 0) (.var 0)) (mul (.var 1) (.var 1))).imp
    (.eq (.var 0) (.var 1))))).imp (.all 0 (.ex 1 (.eq (mul (.var 1) (.var 1)) (.var 0))))

theorem squares_sentence : IsSentence squares := by
  ext n
  simp only [squares, Formula.free, vars_mul, Term.vars, Set.mem_sdiff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_empty_iff_false]
  tauto

/-- What the sentence says in a group. -/
theorem holds_squares {G : Type w} [Group G] (y : Empty → G) (a : ℕ → G) :
    squares.Holds (grpStr y) a ↔
      ((∀ p q : G, p * p = q * q → p = q) → ∀ p : G, ∃ q, q * q = p) := Iff.rfl

/-- In a finite group the sentence is true: an injective map of a finite set to itself is surjective. -/
theorem finite_true {G : Type w} [Group G] [Finite G] (y : Empty → G) :
    True' (grpStr y) squares := by
  intro a
  rw [holds_squares]
  intro h
  have inj : Function.Injective fun q : G => q * q := fun p q e => h p q e
  exact Finite.surjective_of_injective inj

/-- In `ℤ` with addition the square of `x` is `x + x`; different integers have different doubles, and `1`
is not a double. -/
theorem int_false (a : ℕ → Multiplicative ℤ) : ¬ squares.Holds (group (Multiplicative ℤ)) a := by
  have doubles : ∀ p q : ℤ, p + p = q + q → p = q := fun p q h => by omega
  have one_not : ∀ q : ℤ, q + q ≠ 1 := fun q => by omega
  rw [group, holds_squares]
  intro h
  obtain ⟨q, hq⟩ := h (fun p q e => doubles p q e) (Multiplicative.ofAdd (1 : ℤ))
  exact one_not q hq

theorem not_derivable : ¬ Derives axioms squares := fun d =>
  int_false (fun _ => 1) (derives_sound d (group_model Empty.elim) _)

/-- **logic.truth.false-finite-truth.witness.** The sentence `squares` is true in every finite group and
false in the group `ℤ`; so it is not derivable from the axioms of groups, and the claim that sentences
true in all finite groups are derivable is false. Step 2: what is derivable from the axioms is true in
every group; and each model of the axioms in which `squares` is false is infinite. -/
theorem false_finite_truth :
    IsSentence squares ∧
    (∀ (G : Type w) [Group G] [Finite G], True' (group G) squares) ∧
    (∀ a, ¬ squares.Holds (group (Multiplicative ℤ)) a) ∧
    ¬ Derives axioms squares ∧
    (¬ ∀ φ : Formula G₀, IsSentence φ →
      (∀ (G : Type w) [Group G] [Finite G], True' (group G) φ) → Derives axioms φ) ∧
    (∀ φ : Formula G₀, Derives axioms φ → ∀ (G : Type w) [Group G], True' (group G) φ) ∧
    ∀ (M : Type w) [Nonempty M] (S : Str G₀ M), IsModel S axioms → ¬ True' S squares →
      Infinite M := by
  have fin : ∀ (G : Type w) [Group G] [Finite G], True' (group G) squares :=
    fun G _ _ => finite_true Empty.elim
  refine ⟨squares_sentence, fin, int_false, not_derivable,
    fun h => not_derivable (h squares squares_sentence fin),
    fun φ d G _ => derives_sound d (group_model Empty.elim), fun M _ S hS h => ?_⟩
  by_contra hM
  have : Finite M := not_infinite_iff_finite.1 hM
  obtain ⟨_, y, rfl⟩ := model_group S hS
  exact h (finite_true y)

end Arche.Lessons.Next.N8Truth.Squares
