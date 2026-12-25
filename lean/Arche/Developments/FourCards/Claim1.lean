import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.FourCards.Claim1

/-!
Certificate for the claim `m1` of `dev.logic.sentences.values.four-cards`, stated in the section
"Only one way to break a promise".

A claim about one card is a map `C : Bool → Bool → Bool`. In `C p q` the value `p` says "the letter
is a vowel" and `q` says "the number is even".
-/

/-- The four cards on the table, named by the side that one sees. -/
inductive Card
  | E | K | four | seven
  deriving DecidableEq, Fintype

/-- What is left of the claim `C` for a card, as a map of the hidden value: the visible side gives
`p = 1` for E, `p = 0` for K, `q = 1` for the card 4 and `q = 0` for the card 7. -/
def left (C : Bool → Bool → Bool) : Card → Bool → Bool
  | .E, q => C true q
  | .K, q => C false q
  | .four, p => C p true
  | .seven, p => C p false

/-- The rule of the claim: `C` takes both values while the hidden value varies. -/
def MustTurn (C : Bool → Bool → Bool) (c : Card) : Prop :=
  (∃ x, left C c x = true) ∧ ∃ x, left C c x = false

/-- Turning the cards of `T` settles whether `C` is true of all four cards: two ways to fill in the
hidden sides that agree on the cards of `T` give the same answer. -/
def Settles (C : Bool → Bool → Bool) (T : Set Card) : Prop :=
  ∀ h h' : Card → Bool, (∀ c ∈ T, h c = h' c) →
    ((∀ c, left C c (h c) = true) ↔ ∀ c, left C c (h' c) = true)

/-- "If the letter is a vowel, then the number is even." -/
def claim (p q : Bool) : Bool := !p || q

/-- The converse, "if the number is even, then the letter is a vowel". -/
def converse (p q : Bool) : Bool := !q || p

/-- "Not both a vowel and an even number." -/
def notBoth (p q : Bool) : Bool := !(p && q)

/-- If no visible side refutes `C` already, a set of cards settles the question exactly if it
contains every card for which `C` takes both values. -/
theorem settles_iff (C : Bool → Bool → Bool) (hC : ∀ c, ∃ x, left C c x = true) (T : Set Card) :
    Settles C T ↔ ∀ c, MustTurn C c → c ∈ T := by
  constructor
  · rintro hT c ⟨-, y, hy⟩
    by_contra hc
    choose h hh using hC
    have := (hT h (Function.update h c y) fun d hd => by
      rw [Function.update_of_ne]; rintro rfl; exact hc hd).1 hh c
    rw [Function.update_self, hy] at this
    exact absurd this (by decide)
  · intro hT
    have key : ∀ h h' : Card → Bool, (∀ c ∈ T, h c = h' c) →
        (∀ c, left C c (h c) = true) → ∀ c, left C c (h' c) = true := by
      intro h h' hh hv c
      by_cases hc : c ∈ T
      · rw [← hh c hc]; exact hv c
      · by_contra hf
        exact hc (hT c ⟨hC c, _, by simpa using hf⟩)
    exact fun h h' hh => ⟨key h h' hh, key h' h fun c hc => (hh c hc).symm⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the three sentences: which pairs `(p, q)` they allow
    ((∀ p q, claim p q = true ↔ (p = true → q = true)) ∧
      (∀ p q, converse p q = true ↔ (q = true → p = true)) ∧
      ∀ p q, notBoth p q = true ↔ ¬ (p = true ∧ q = true)) ∧
    -- the rule "`C` takes both values" for the cards to be turned is the right one: if no visible side
    -- refutes `C` already, the sets of cards that settle the question are those that contain these
    (∀ C : Bool → Bool → Bool, (∀ c, ∃ x, left C c x = true) →
      ∀ T : Set Card, Settles C T ↔ ∀ c, MustTurn C c → c ∈ T) ∧
    ((∀ c, ∃ x, left claim c x = true) ∧ (∀ c, ∃ x, left converse c x = true) ∧
      ∀ c, ∃ x, left notBoth c x = true) ∧
    -- `p → q`: exactly E and 7
    (∀ c, MustTurn claim c ↔ c = .E ∨ c = .seven) ∧
    -- `q → p`: exactly 4 and K
    (∀ c, MustTurn converse c ↔ c = .four ∨ c = .K) ∧
    -- `¬ (p ∧ q)`: exactly E and 4
    (∀ c, MustTurn notBoth c ↔ c = .E ∨ c = .four) ∧
    -- what is left of `p → q`: `q` for E, true for K and 4, `¬ p` for 7
    (∀ q, left claim .E q = q) ∧ (∀ q, left claim .K q = true) ∧
    (∀ p, left claim .four p = true) ∧ ∀ p, left claim .seven p = !p := by
  refine ⟨by decide, settles_iff, by decide, ?_, ?_, ?_, by decide, by decide, by decide,
    by decide⟩ <;> unfold MustTurn <;> decide

end Arche.Developments.FourCards.Claim1
