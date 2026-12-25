import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.logic.sentences.values.four-cards.yaml`.

Formulas are written out as a type of their own, with the four tables of the reading as the rules for
their values. The value `1` is `true` and the value `0` is `false`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.FourCards

/-! ### Formulas and their values -/

/-- Formulas built from the variables in `V` with the signs "not", "and", "or" and "if … then". -/
inductive Formula (V : Type*) where
  | var : V → Formula V
  | neg : Formula V → Formula V
  | and : Formula V → Formula V → Formula V
  | or : Formula V → Formula V → Formula V
  | imp : Formula V → Formula V → Formula V

/-- The table of "and". -/
def andTable : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => false

/-- The table of "or". -/
def orTable : Bool → Bool → Bool
  | true, true => true
  | true, false => true
  | false, true => true
  | false, false => false

/-- The table of "if … then". -/
def impTable : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => true
  | false, false => true

/-- The table of "not". -/
def negTable : Bool → Bool
  | true => false
  | false => true

/-- The value of a formula, if `v` gives the values of the variables. -/
def Formula.value {V : Type*} (v : V → Bool) : Formula V → Bool
  | var x => v x
  | neg A => negTable (A.value v)
  | and A B => andTable (A.value v) (B.value v)
  | or A B => orTable (A.value v) (B.value v)
  | imp A B => impTable (A.value v) (B.value v)

/-- Two formulas are equivalent if they have the same value whatever the values of the variables are. -/
def Equivalent {V : Type*} (A B : Formula V) : Prop := ∀ v : V → Bool, A.value v = B.value v

/-- The tables say what "not", "and", "or" and "if … then" mean for statements in Lean. -/
theorem tables_and_words (a b : Bool) :
    (negTable a = true ↔ ¬ a = true) ∧ (andTable a b = true ↔ a = true ∧ b = true) ∧
    (orTable a b = true ↔ a = true ∨ b = true) ∧
    (impTable a b = true ↔ (a = true → b = true)) := by
  cases a <;> cases b <;> decide

/-- The names of three variables. -/
inductive Three | p | q | r

/-- The names of two variables. -/
inductive Two | p | q

/-- Drill `dev.logic.sentences.values.four-cards/three-letters`. If `p` has the value `1` and `q` and
`r` have the value `0`, then `p → (q → r)` has the value `1`, `(p ∨ q) → r` the value `0` and
`(p → q) → r` the value `1`. The brackets `q → r`, `p ∨ q` and `p → q` have the values `1`, `1`, `0`.
The last part says that an implication with a false first part is true. -/
theorem three_letters (v : Three → Bool) (hp : v .p = true) (hq : v .q = false)
    (hr : v .r = false) :
    let p := Formula.var Three.p
    let q := Formula.var Three.q
    let r := Formula.var Three.r
    ((p.imp (q.imp r)).value v = true ∧ ((p.or q).imp r).value v = false ∧
      ((p.imp q).imp r).value v = true) ∧
    ((q.imp r).value v = true ∧ (p.or q).value v = true ∧ (p.imp q).value v = false) ∧
    (∀ A B : Formula Three, A.value v = false → (A.imp B).value v = true) := by
  refine ⟨?_, ?_, fun A B h => ?_⟩
  · simp [Formula.value, hp, hq, hr, impTable, orTable]
  · simp [Formula.value, hp, hq, hr, impTable, orTable]
  · simp only [Formula.value, h]
    cases B.value v <;> rfl

/-- Drill `dev.logic.sentences.values.four-cards/strange-but-true`. "If `3` is even, then `5` is even",
"`3` is even or `5` is odd" and "if `5` is even, then `3` is odd" are true, and "if `3` is odd, then `5`
is even" is false. In the first and the last the first part is false; in the second the first part is
true and the second is false; in the third the part "`5` is odd" is true. -/
theorem strange_but_true :
    ((Even (3 : ℤ) → Even (5 : ℤ)) ∧ ¬ (Odd (3 : ℤ) → Even (5 : ℤ)) ∧
      (Even (3 : ℤ) ∨ Odd (5 : ℤ)) ∧ (Even (5 : ℤ) → Odd (3 : ℤ))) ∧
    (¬ Even (3 : ℤ) ∧ ¬ Even (5 : ℤ) ∧ Odd (3 : ℤ) ∧ Odd (5 : ℤ)) := by
  decide

/-! ### Other claims, other cards -/

/-- The four cards on the table, named by the side that one sees. -/
inductive Shown | E | K | four | seven
  deriving DecidableEq, Fintype

/-- What is on the backs of the four cards: a number behind E and behind K, and a letter behind `4` and
behind `7`. `L` is the set of letters. -/
structure Backs (L : Type*) where
  behindE : ℕ
  behindK : ℕ
  behindFour : L
  behindSeven : L

section Cards

variable {L : Type*}

/-- The four cards with both sides, the letter and the number, if `e` and `k` are the letters E and K. -/
def card (e k : L) (d : Backs L) : Shown → L × ℕ
  | .E => (e, d.behindE)
  | .K => (k, d.behindK)
  | .four => (d.behindFour, 4)
  | .seven => (d.behindSeven, 7)

/-- The claim `C` is true of all four cards. -/
def TrueOfAll (e k : L) (C : L × ℕ → Prop) (d : Backs L) : Prop := ∀ i, C (card e k d i)

/-- The backs are `d`, and the cards in `S` have been turned. Now one knows whether `C` is true of all
four cards: the answer is the same for all backs that agree with what one has seen. -/
def Settled (e k : L) (C : L × ℕ → Prop) (d : Backs L) (S : Finset Shown) : Prop :=
  ∀ d' : Backs L, (∀ i ∈ S, card e k d' i = card e k d i) →
    (TrueOfAll e k C d' ↔ TrueOfAll e k C d)

/-- The cards in `N` are those that one must turn to test `C`. To turn the cards of `S` settles the
question whatever is on the backs exactly if `S` contains `N`. Also, if `C` is in fact true of all four
cards, nothing less than all of `N` settles it, even if one looks at the cards one after another; and `C`
can be true of all four cards. -/
def MustTurn (e k : L) (C : L × ℕ → Prop) (N : Finset Shown) : Prop :=
  (∀ S, (∀ d, Settled e k C d S) ↔ N ⊆ S) ∧
  (∀ d, TrueOfAll e k C d → ∀ S, Settled e k C d S ↔ N ⊆ S) ∧
  ∃ d, TrueOfAll e k C d

/-- One must turn the cards `N` if no other card can break the claim, and each card in `N` can break it,
whatever is on the other cards. -/
theorem mustTurn {e k : L} {C : L × ℕ → Prop} {N : Finset Shown}
    (safe : ∀ i ∉ N, ∀ d, C (card e k d i))
    (breaks : ∀ i ∈ N, ∀ d, ∃ d', (∀ j, j ≠ i → card e k d' j = card e k d j) ∧
      ¬ C (card e k d' i))
    (can : ∃ d, TrueOfAll e k C d) : MustTurn e k C N := by
  have enough : ∀ S, N ⊆ S → ∀ d, Settled e k C d S := by
    intro S hS d d' h
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ N
    · rw [h i (hS hi)]
    · exact iff_of_true (safe i hi d') (safe i hi d)
  have needed : ∀ d, TrueOfAll e k C d → ∀ S, Settled e k C d S → N ⊆ S := by
    intro d hd S h i hi
    by_contra hiS
    obtain ⟨d', h1, h2⟩ := breaks i hi d
    exact h2 ((h d' fun j hj => h1 j fun hji => hiS (hji ▸ hj)).2 hd i)
  obtain ⟨d₀, h₀⟩ := can
  exact ⟨fun S => ⟨fun h => needed d₀ h₀ S (h d₀), enough S⟩,
    fun d hd S => ⟨needed d hd S, fun h => enough S h d⟩, d₀, h₀⟩

/-- Drill `dev.logic.sentences.values.four-cards/how-many-cards`. `L` is any set of letters, some of them
vowels, with E a vowel and K not a vowel. On the backs there may be any numbers and any letters. The cards
to turn are chosen before the first is turned, and the choice must settle the question whatever is on the
backs: this is the first part of `MustTurn`.
"A vowel or an even number, or both" is tested by the two cards K and `7`; "if a card has an even number,
it has a vowel" by the two cards K and `4`; "a vowel or an even number, but not both" by all four.
The next part says which cards break the first two sentences: those with no vowel and an odd number, and
those with an even number and no vowel. The last part says that for the third sentence each side leaves
the question to the other: with a vowel the number must be odd, with another letter it must be even, with
an even number the letter must not be a vowel, and with an odd number it must be one. -/
theorem how_many_cards (Vowel : L → Prop) (e k : L) (he : Vowel e) (hk : ¬ Vowel k) :
    let orBoth : L × ℕ → Prop := fun c => Vowel c.1 ∨ Even c.2
    let ifEven : L × ℕ → Prop := fun c => Even c.2 → Vowel c.1
    let notBoth : L × ℕ → Prop := fun c => (Vowel c.1 ∨ Even c.2) ∧ ¬ (Vowel c.1 ∧ Even c.2)
    ((MustTurn e k orBoth {.K, .seven} ∧ ({.K, .seven} : Finset Shown).card = 2) ∧
      (MustTurn e k ifEven {.K, .four} ∧ ({.K, .four} : Finset Shown).card = 2) ∧
      (MustTurn e k notBoth Finset.univ ∧ (Finset.univ : Finset Shown).card = 4)) ∧
    ((∀ c, ¬ orBoth c ↔ ¬ Vowel c.1 ∧ Odd c.2) ∧ (∀ c, ¬ ifEven c ↔ Even c.2 ∧ ¬ Vowel c.1)) ∧
    (∀ c, (Vowel c.1 → (notBoth c ↔ Odd c.2)) ∧ (¬ Vowel c.1 → (notBoth c ↔ Even c.2)) ∧
      (Even c.2 → (notBoth c ↔ ¬ Vowel c.1)) ∧ (Odd c.2 → (notBoth c ↔ Vowel c.1))) := by
  intro orBoth ifEven notBoth
  have h0 : Even 0 := by decide
  have h1 : ¬ Even 1 := by decide
  have h4 : Even 4 := by decide
  have h7 : ¬ Even 7 := by decide
  have o7 : Odd 7 := by decide
  refine ⟨⟨⟨mustTurn ?_ ?_ ⟨⟨0, 0, e, e⟩, ?_⟩, rfl⟩, ⟨mustTurn ?_ ?_ ⟨⟨0, 1, e, e⟩, ?_⟩, rfl⟩,
    ⟨mustTurn ?_ ?_ ⟨⟨1, 0, k, e⟩, ?_⟩, rfl⟩⟩, ⟨fun c => ?_, fun c => ?_⟩, fun c => ?_⟩
  · intro i hi d
    cases i <;> simp_all [orBoth, card]
  · intro i hi d
    cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
      false_or] at hi
    · exact ⟨{ d with behindK := 1 }, fun j hj => by cases j <;> simp_all [card],
        by simp [orBoth, card, hk]⟩
    · exact ⟨{ d with behindSeven := k }, fun j hj => by cases j <;> simp_all [card],
        by simp [orBoth, card, hk, h7]⟩
  · intro i
    cases i <;> simp [orBoth, card, he, h4]
  · intro i hi d
    cases i <;> simp_all [ifEven, card]
  · intro i hi d
    cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
      false_or] at hi
    · exact ⟨{ d with behindK := 0 }, fun j hj => by cases j <;> simp_all [card],
        by simp [ifEven, card, hk]⟩
    · exact ⟨{ d with behindFour := k }, fun j hj => by cases j <;> simp_all [card],
        by simp [ifEven, card, hk, h4]⟩
  · intro i
    cases i <;> simp [ifEven, card, he]
  · exact fun i hi => absurd (Finset.mem_univ i) hi
  · intro i _ d
    cases i
    · exact ⟨{ d with behindE := 0 }, fun j hj => by cases j <;> simp_all [card],
        by simp [notBoth, card, he]⟩
    · exact ⟨{ d with behindK := 1 }, fun j hj => by cases j <;> simp_all [card],
        by simp [notBoth, card, hk]⟩
    · exact ⟨{ d with behindFour := e }, fun j hj => by cases j <;> simp_all [card],
        by simp [notBoth, card, he, h4]⟩
    · exact ⟨{ d with behindSeven := k }, fun j hj => by cases j <;> simp_all [card],
        by simp [notBoth, card, hk, h7]⟩
  · intro i
    cases i <;> simp [notBoth, card, he, hk, h4, o7]
  · simp only [orBoth, ← Nat.not_even_iff_odd]; tauto
  · simp only [ifEven]; tauto
  · simp only [notBoth, ← Nat.not_even_iff_odd]; tauto

end Cards

/-- Drill `dev.logic.sentences.values.four-cards/deny-the-promise`. `R` is "it rains" and `C` is "the
match is cancelled", and all four cases are possible. Only "it rains, and the match is not cancelled" is
true exactly if "if it rains, the match is cancelled" is false. For each of the other three there is a
case in which this fails. The next part is the notes: on a dry day the second sentence and the given one
are both true; on a dry day with a cancelled match the third and the given one are both true; and where the
fourth is true, the given one is true. The last part belongs to the explanation: in the case "rain, not
cancelled" the second and the third sentence are true and the fourth is false. With the notes, the second
and the third are true in other cases too. -/
theorem deny_the_promise :
    ((∀ R C : Prop, (R ∧ ¬ C) ↔ ¬ (R → C)) ∧
      (¬ ∀ R C : Prop, (R → ¬ C) ↔ ¬ (R → C)) ∧
      (¬ ∀ R C : Prop, (¬ R → C) ↔ ¬ (R → C)) ∧
      ¬ ∀ R C : Prop, (¬ R ∧ C) ↔ ¬ (R → C)) ∧
    ((∀ R C : Prop, ¬ R → (R → ¬ C) ∧ (R → C)) ∧
      (∀ R C : Prop, ¬ R ∧ C → (¬ R → C) ∧ (R → C)) ∧
      (∀ R C : Prop, ¬ R ∧ C → (R → C))) ∧
    (∀ R C : Prop, R ∧ ¬ C → (R → ¬ C) ∧ (¬ R → C) ∧ ¬ (¬ R ∧ C)) := by
  refine ⟨⟨fun R C => by tauto, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    ⟨fun R C => by tauto, fun R C => by tauto, fun R C => by tauto⟩, fun R C => by tauto⟩
  · have := h False True; tauto
  · have := h False True; tauto
  · have := h False True; tauto

/-! ### The same, or another sentence? -/

/-- Drill `dev.logic.sentences.values.four-cards/same-as-if`. `p ∨ q`, `¬q → p` and `¬(¬p ∧ ¬q)` are
equivalent to `¬p → q`, and `p → ¬q` and `q → ¬p` are not. `¬p → q` is false only if `p` and `q` are both
false, and the first, the second and the last formula are false in exactly this case. The third and the
fourth formula are false only if `p` and `q` are both true, and there `¬p → q` is true. These two are
equivalent to each other. -/
theorem same_as_if :
    let p := Formula.var Two.p
    let q := Formula.var Two.q
    let given := p.neg.imp q
    (Equivalent (p.or q) given ∧ Equivalent (q.neg.imp p) given ∧
      ¬ Equivalent (p.imp q.neg) given ∧ ¬ Equivalent (q.imp p.neg) given ∧
      Equivalent (p.neg.and q.neg).neg given) ∧
    (∀ v : Two → Bool,
      (given.value v = false ↔ v .p = false ∧ v .q = false) ∧
      ((p.or q).value v = false ↔ v .p = false ∧ v .q = false) ∧
      ((q.neg.imp p).value v = false ↔ v .p = false ∧ v .q = false) ∧
      ((p.neg.and q.neg).neg.value v = false ↔ v .p = false ∧ v .q = false)) ∧
    (∀ v : Two → Bool,
      ((p.imp q.neg).value v = false ↔ v .p = true ∧ v .q = true) ∧
      ((q.imp p.neg).value v = false ↔ v .p = true ∧ v .q = true) ∧
      (v .p = true → v .q = true → given.value v = true)) ∧
    Equivalent (p.imp q.neg) (q.imp p.neg) := by
  intro p q given
  refine ⟨⟨fun v => ?_, fun v => ?_, fun h => ?_, fun h => ?_, fun v => ?_⟩,
    fun v => ⟨?_, ?_, ?_, ?_⟩, fun v => ⟨?_, ?_, ?_⟩, fun v => ?_⟩
  case refine_3 => exact absurd (h fun _ => true) (by decide)
  case refine_4 => exact absurd (h fun _ => true) (by decide)
  all_goals
    simp only [p, q, given, Formula.value]
    cases v .p <;> cases v .q <;> decide

/-- Drill `dev.logic.sentences.values.four-cards/wrong-way`, for all whole numbers. The first part is the
second and the third line: if `n = 2k + 1`, then `5n + 1 = 10k + 6`, and this is `2(5k + 3)`, an even
number. Together the lines prove "if `n` is odd, then `5n + 1` is even". The last line states the converse,
for every whole number `n`. To conclude it from there is wrong: "if `n` is divisible by `4`, then `n` is
even" is true for every `n`, and its converse is false for `n = 6`. The last part says that the sentence
in the last line is true all the same, that it has the same content as its contrapositive, and that the
calculation proposed for the contrapositive is right. -/
theorem wrong_way :
    ((∀ n k : ℤ, n = 2 * k + 1 → 5 * n + 1 = 10 * k + 6) ∧
      (∀ k : ℤ, 10 * k + 6 = 2 * (5 * k + 3) ∧ Even (10 * k + 6)) ∧
      (∀ n : ℤ, Odd n → Even (5 * n + 1))) ∧
    ((¬ ∀ A B : ℤ → Prop, (∀ n, A n → B n) → ∀ n, B n → A n) ∧
      (∀ n : ℤ, 4 ∣ n → Even n) ∧ Even (6 : ℤ) ∧ ¬ (4 : ℤ) ∣ 6) ∧
    ((∀ n : ℤ, Even (5 * n + 1) → Odd n) ∧
      (∀ n : ℤ, (Even (5 * n + 1) → Odd n) ↔ (Even n → Odd (5 * n + 1))) ∧
      (∀ n k : ℤ, n = 2 * k → 5 * n + 1 = 10 * k + 1) ∧ (∀ k : ℤ, Odd (10 * k + 1))) := by
  have l1 : ∀ n k : ℤ, n = 2 * k + 1 → 5 * n + 1 = 10 * k + 6 := fun n k h => by rw [h]; ring
  have l2 : ∀ k : ℤ, 10 * k + 6 = 2 * (5 * k + 3) ∧ Even (10 * k + 6) :=
    fun k => ⟨by ring, 5 * k + 3, by ring⟩
  have c1 : ∀ n k : ℤ, n = 2 * k → 5 * n + 1 = 10 * k + 1 := fun n k h => by rw [h]; ring
  have c2 : ∀ k : ℤ, Odd (10 * k + 1) := fun k => ⟨5 * k, by ring⟩
  have four : ∀ n : ℤ, 4 ∣ n → Even n := by
    rintro n ⟨m, rfl⟩
    exact ⟨2 * m, by ring⟩
  have six : Even (6 : ℤ) := by decide
  have nsix : ¬ (4 : ℤ) ∣ 6 := by decide
  have contra : ∀ n : ℤ, (Even (5 * n + 1) → Odd n) ↔ (Even n → Odd (5 * n + 1)) := by
    intro n
    rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd]
    tauto
  refine ⟨⟨l1, l2, ?_⟩, ⟨fun h => nsix (h _ _ four 6 six), four, six, nsix⟩,
    fun n => (contra n).2 ?_, contra, c1, c2⟩
  · rintro n ⟨k, hk⟩
    rw [l1 n k hk]
    exact (l2 k).2
  · rintro ⟨k, hk⟩
    rw [c1 n k (by rw [hk]; ring)]
    exact c2 k

/-! ### From the table to the formula -/

/-- Drill `dev.logic.sentences.values.four-cards/both-or-neither`. The first and the third formula are
true exactly if `p` and `q` have the same value. The second and the fourth are true exactly if the values
are different, so they are not right; both are false if `p` and `q` are true. The last part is the
explanation: `p ∧ q` and `¬p ∧ ¬q` are each true in one of the two lines with equal values, `¬p ∨ q` is
false only for `p` true and `q` false, and `p ∨ ¬q` only for `p` false and `q` true. -/
theorem both_or_neither :
    let p := Formula.var Two.p
    let q := Formula.var Two.q
    let Right : Formula Two → Prop := fun A => ∀ v, A.value v = true ↔ v .p = v .q
    let first := (p.and q).or (p.neg.and q.neg)
    let second := (p.or q).and (p.neg.or q.neg)
    let third := (p.neg.or q).and (p.or q.neg)
    let fourth := (p.and q.neg).or (p.neg.and q)
    (Right first ∧ ¬ Right second ∧ Right third ∧ ¬ Right fourth) ∧
    (∀ v : Two → Bool, (second.value v = true ↔ v .p ≠ v .q) ∧
      (fourth.value v = true ↔ v .p ≠ v .q)) ∧
    (∀ v : Two → Bool, v .p = true → v .q = true →
      second.value v = false ∧ fourth.value v = false) ∧
    (∀ v : Two → Bool,
      ((p.and q).value v = true ↔ v .p = true ∧ v .q = true) ∧
      ((p.neg.and q.neg).value v = true ↔ v .p = false ∧ v .q = false) ∧
      ((p.neg.or q).value v = false ↔ v .p = true ∧ v .q = false) ∧
      ((p.or q.neg).value v = false ↔ v .p = false ∧ v .q = true)) := by
  intro p q Right first second third fourth
  have differ : ∀ v : Two → Bool, (second.value v = true ↔ v .p ≠ v .q) ∧
      (fourth.value v = true ↔ v .p ≠ v .q) := by
    intro v
    simp only [p, q, second, fourth, Formula.value]
    cases v .p <;> cases v .q <;> decide
  refine ⟨⟨fun v => ?_, fun h => ?_, fun v => ?_, fun h => ?_⟩, differ, fun v hp hq => ?_,
    fun v => ?_⟩
  · simp only [p, q, first, Formula.value]
    cases v .p <;> cases v .q <;> decide
  · exact ((differ fun _ => true).1.1 ((h fun _ => true).2 rfl)) rfl
  · simp only [p, q, third, Formula.value]
    cases v .p <;> cases v .q <;> decide
  · exact ((differ fun _ => true).2.1 ((h fun _ => true).2 rfl)) rfl
  · simp [p, q, second, fourth, Formula.value, hp, hq, andTable, orTable, negTable]
  · simp only [p, q, Formula.value]
    cases v .p <;> cases v .q <;> decide

/-- A line of a table for `n` variables gives each variable a value. -/
abbrev Line (n : ℕ) : Type := Fin n → Bool

/-- A table for `n` variables gives each line a value. -/
abbrev Table (n : ℕ) : Type := Line n → Bool

/-- The lines in which a table has the value `1`. -/
def ones {n : ℕ} (t : Table n) : Finset (Line n) := Finset.univ.filter fun l => t l = true

/-- The variables `p`, `q`, `r` have the numbers `0`, `1`, `2`. The value never changes if only the value
of `r` is changed: it is the same in two lines that agree at `p` and `q`. -/
def IgnoresR (t : Table 3) : Prop := ∀ l l' : Line 3, l 0 = l' 0 → l 1 = l' 1 → t l = t l'

/-- The tables for `p`, `q`, `r` that ignore `r` are the tables for `p` and `q`. -/
def ignoresREquiv : {t : Table 3 // IgnoresR t} ≃ Table 2 where
  toFun t := fun m => t.1 ![m 0, m 1, false]
  invFun s := ⟨fun l => s ![l 0, l 1], fun l l' h0 h1 => by simp only [h0, h1]⟩
  left_inv t := Subtype.ext (funext fun l => t.2 _ _ rfl rfl)
  right_inv s := funext fun m => congrArg s (by ext i; fin_cases i <;> rfl)

/-- Drill `dev.logic.sentences.values.four-cards/count-tables`. A table for three variables has `8` lines,
and there are `256` tables. Exactly `28` of them have the value `1` in exactly two lines, and in exactly
`16` the value never changes if only the value of `r` is changed. The last part is the calculation of the
explanation; the tables for `p` and `q` have `4` lines, and there are `16` of them. -/
theorem count_tables :
    (Fintype.card (Line 3) = 8 ∧ Fintype.card (Table 3) = 256 ∧
      Nat.card {t : Table 3 // (ones t).card = 2} = 28 ∧
      Nat.card {t : Table 3 // IgnoresR t} = 16) ∧
    (2 ^ 3 = 8 ∧ 2 ^ 8 = 256 ∧ 8 * 7 / 2 = 28 ∧ 2 ^ 4 = 16) ∧
    (Fintype.card (Line 2) = 4 ∧ Fintype.card (Table 2) = 16) := by
  have two : Nat.card {t : Table 3 // (ones t).card = 2} = 28 := by
    let f : {t : Table 3 // (ones t).card = 2} ≃ {s : Finset (Line 3) // s.card = 2} :=
      { toFun := fun t => ⟨ones t.1, t.2⟩
        invFun := fun s => ⟨fun l => decide (l ∈ s.1), by
          have : ones (fun l => decide (l ∈ s.1)) = s.1 := by ext l; simp [ones]
          rw [this]; exact s.2⟩
        left_inv := fun t => Subtype.ext (funext fun l => by simp [ones])
        right_inv := fun s => Subtype.ext (by ext l; simp [ones]) }
    rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_finset_len]
    simp [Nat.choose]
  refine ⟨⟨by simp, by simp, two, ?_⟩, by norm_num, by simp, by simp⟩
  rw [Nat.card_congr ignoresREquiv, Nat.card_eq_fintype_card]
  simp

end Arche.Drills.Items.FourCards
