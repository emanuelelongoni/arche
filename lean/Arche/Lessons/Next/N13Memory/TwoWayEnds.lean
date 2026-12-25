import Arche.Lessons.Automata.TwoWay
import Arche.Lessons.Automata.MyhillNerode

/-! Two-way automata that see both ends of the word. -/

namespace Arche.Lessons.Next.N13Memory.TwoWayEnds

open Arche.Lessons.Automata

/-- The alphabet `Σ ∪ {⊢, ⊣}`: the letters of `Σ` and two further letters. -/
inductive Walled (α : Type) where
  | letter (a : α)
  | left
  | right

variable {α Q : Type}

/-- The word `⊢ w`. -/
def opened (w : List α) : List (Walled α) := .left :: w.map .letter

/-- The word `⊢ w ⊣`. -/
def walled (w : List α) : List (Walled α) := opened w ++ [.right]

/-- The language of the words `w` over `Σ` with `⊢ w ⊣ ∈ K`. -/
def between (K : Language (Walled α)) : Language α := {w | walled w ∈ K}

lemma walled_append (u w : List α) :
    walled (u ++ w) = opened u ++ (w.map .letter ++ [.right]) := by
  simp [walled, opened]

/-- Step 1. Equal futures of `⊢u` and `⊢v` in `K` give equal futures of `u` and `v` in `L`. -/
lemma futures (K : Language (Walled α)) (u v : List α)
    (h : MyhillNerode.res K (opened u) = MyhillNerode.res K (opened v)) :
    MyhillNerode.res (between K) u = MyhillNerode.res (between K) v := by
  have key (u w : List α) : w ∈ MyhillNerode.res (between K) u ↔
      w.map .letter ++ [.right] ∈ MyhillNerode.res K (opened u) := by
    change walled (u ++ w) ∈ K ↔ opened u ++ (w.map .letter ++ [.right]) ∈ K
    rw [walled_append]
  ext w
  rw [key, key, h]

/-- Step 2. If `K` is regular, then `L` has only finitely many futures and is regular. -/
lemma regular_between (K : Language (Walled α)) (hK : K.IsRegular) :
    (between K).IsRegular := by
  have : Finite (MyhillNerode.R K) := (MyhillNerode.existence K).1.mp hK
  apply (MyhillNerode.existence (between K)).1.mpr
  let f : MyhillNerode.R (between K) → MyhillNerode.R K :=
    fun r => ⟨_, opened r.property.choose, rfl⟩
  apply Finite.of_injective f
  intro r s h
  apply Subtype.ext
  rw [← r.property.choose_spec, ← s.property.choose_spec]
  exact futures K _ _ (congrArg Subtype.val h)

/-- logic.finite.two-way-ends.proof. For every two-way automaton over `Σ ∪ {⊢, ⊣}` with finitely
many states the words `w` over `Σ` for which it accepts `⊢ w ⊣` form a regular language. Accepting
means: begun at the first letter in the state `start`, it leaves the word at the right end in a
state of `F`. -/
theorem two_way_ends [Finite α] [Finite Q] (δ : Q → Walled α → Bool × Q) (start : Q) (F : Set Q) :
    Language.IsRegular
      ({w | ∃ r ∈ F, TwoWay.exits δ (walled w) 1 start r} : Language α) := by
  have h := regular_between _ (TwoWay.regular δ start F)
  refine Eq.subst (motive := Language.IsRegular) ?_ h
  symm
  ext w
  change _ ↔ walled w ≠ [] ∧ ∃ r ∈ F, TwoWay.exits δ (walled w) 1 start r
  exact ⟨fun k => ⟨by simp [walled], k⟩, And.right⟩

end Arche.Lessons.Next.N13Memory.TwoWayEnds
