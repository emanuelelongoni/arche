import Arche.Lessons.First.W1Types.Heyting
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.PNat.Interval
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.EachItsOwn

/-!
Certificates for the drills of `library/drills/dev.logic.objects.dependent.each-its-own.yaml`.

The product `∏ x : A, B x` is the type `(x : A) → B x` of Lean and the sum is `Σ x : A, B x`. A statement
`p` is read as the type `PLift p` of its proofs. The functions that the drills ask for are definitions
between types, so they are programs, and they use no axiom.
-/

open Arche.Lessons.Lambda.Kripke (F D neg)
open Arche.Lessons.First.W1Types.Terms
open Arche.Lessons.First.W1Types.Heyting

universe u v w

/-! ### Every and some, as types -/

/-- Drill `dev.logic.objects.dependent.each-its-own/count-elements`. Let `A` be a type whose elements are
exactly `e 0`, `e 1`, `e 2` (the `1`, `2`, `3` of the drill), and let the three types of the family have
`2`, `3` and `4` elements. Then the product has `24`, the sum `9`, and the type of functions from `A` to
the second type `27` elements. For every finite type and every family of finite types, the size of the
product is the product of the sizes, and the size of the sum is their sum. -/
theorem count_elements :
    (∀ (A : Type u) (B : A → Type v) (e : Fin 3 ≃ A),
      Nat.card (B (e 0)) = 2 → Nat.card (B (e 1)) = 3 → Nat.card (B (e 2)) = 4 →
      Nat.card ((x : A) → B x) = 24 ∧ Nat.card (Σ x : A, B x) = 9 ∧
        Nat.card (A → B (e 1)) = 27) ∧
    ∀ (A : Type u) [Fintype A] (B : A → Type v) [∀ x, Finite (B x)],
      Nat.card ((x : A) → B x) = ∏ x, Nat.card (B x) ∧
        Nat.card (Σ x : A, B x) = ∑ x, Nat.card (B x) := by
  have gen : ∀ (A : Type u) [Fintype A] (B : A → Type v) [∀ x, Finite (B x)],
      Nat.card ((x : A) → B x) = ∏ x, Nat.card (B x) ∧
        Nat.card (Σ x : A, B x) = ∑ x, Nat.card (B x) :=
    fun A _ B _ => ⟨Nat.card_pi, Nat.card_sigma⟩
  refine ⟨fun A B e h0 h1 h2 => ?_, gen⟩
  let : Fintype A := Fintype.ofEquiv _ e
  have fin : ∀ x, Finite (B x) := by
    intro x
    obtain ⟨i, rfl⟩ := e.surjective x
    apply Nat.finite_of_card_ne_zero
    fin_cases i <;> simp_all
  refine ⟨?_, ?_, ?_⟩
  · rw [(gen A B).1, ← e.prod_comp, Fin.prod_univ_three, h0, h1, h2]
    norm_num
  · rw [(gen A B).2, ← e.sum_comp, Fin.sum_univ_three, h0, h1, h2]
  · rw [Nat.card_pi, ← e.prod_comp, Fin.prod_univ_three, h1]
    norm_num

/-- The four types of the drill `read-the-sentence`, for any property `S` of numbers in the place of
"is a prime number". -/
def Sentence (S : ℕ → Prop) : Fin 4 → Type :=
  ![(n : ℕ) → Σ p : ℕ, PLift (n < p) × PLift (S p),
    Σ p : ℕ, (n : ℕ) → PLift (n < p) × PLift (S p),
    (n p : ℕ) → PLift (n < p) → PLift (S p),
    Σ n : ℕ, Σ p : ℕ, PLift (n < p) × PLift (S p)]

/-- There are arbitrarily large numbers with the property `S`. -/
def ArbitrarilyLarge (S : ℕ → Prop) : Prop := ∀ n, ∃ p, n < p ∧ S p

/-- What each of the four types says, for every property `S`: it has an element exactly if
the sentence on the right holds. The second never has one. -/
theorem sentence_says (S : ℕ → Prop) :
    (Nonempty (Sentence S 0) ↔ ArbitrarilyLarge S) ∧
    (Nonempty (Sentence S 1) ↔ ∃ p, S p ∧ ∀ n, n < p) ∧ IsEmpty (Sentence S 1) ∧
    (Nonempty (Sentence S 2) ↔ ∀ n p, n < p → S p) ∧
    (Nonempty (Sentence S 3) ↔ ∃ n p, n < p ∧ S p) := by
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, ?_⟩, ⟨?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h⟩ n
    change (n : ℕ) → Σ p : ℕ, PLift (n < p) × PLift (S p) at h
    exact ⟨(h n).1, (h n).2.1.down, (h n).2.2.down⟩
  · choose f h1 h2 using h
    exact ⟨show (n : ℕ) → Σ p : ℕ, PLift (n < p) × PLift (S p) from
      fun n => ⟨f n, ⟨h1 n⟩, ⟨h2 n⟩⟩⟩
  · rintro ⟨p, h⟩
    exact ⟨p, (h 0).2.down, fun n => (h n).1.down⟩
  · rintro ⟨p, -, h⟩
    exact (lt_irrefl _ (h p)).elim
  · rintro ⟨p, h⟩
    exact lt_irrefl _ (h p).1.down
  · rintro ⟨h⟩ n p hp
    change (n p : ℕ) → PLift (n < p) → PLift (S p) at h
    exact (h n p ⟨hp⟩).down
  · exact fun h => ⟨show (n p : ℕ) → PLift (n < p) → PLift (S p) from
      fun n p hp => ⟨h n p hp.down⟩⟩
  · rintro ⟨n, p, h1, h2⟩
    exact ⟨n, p, h1.down, h2.down⟩
  · rintro ⟨n, p, h1, h2⟩
    exact ⟨⟨n, p, ⟨h1⟩, ⟨h2⟩⟩⟩

/-- Drill `dev.logic.objects.dependent.each-its-own/read-the-sentence`. For every property `S` of numbers
the first type has an element exactly if there are arbitrarily large numbers with this property; for the
prime numbers it has one. The second type is empty for every `S`, the prime numbers included, because of
`n = p`. The third is empty for the prime numbers, because of `n = 3` and `p = 4`. The fourth has an element
for the prime numbers, but also for the property "is `2`", which has no arbitrarily large examples. So none
of the last three says "there are arbitrarily large ones". -/
theorem read_the_sentence :
    (∀ S, Nonempty (Sentence S 0) ↔ ArbitrarilyLarge S) ∧
    (ArbitrarilyLarge Nat.Prime ∧ Nonempty (Sentence Nat.Prime 0)) ∧
    (∀ S, IsEmpty (Sentence S 1)) ∧
    (IsEmpty (Sentence Nat.Prime 2) ∧ 3 < 4 ∧ ¬ Nat.Prime 4) ∧
    (Nonempty (Sentence Nat.Prime 3) ∧ Nonempty (Sentence (· = 2) 3) ∧
      ¬ ArbitrarilyLarge (· = 2)) ∧
    (∀ i, (∀ S, Nonempty (Sentence S i) ↔ ArbitrarilyLarge S) ↔ i = 0) ∧
    ∀ S, (Nonempty (Sentence S 1) ↔ ∃ p, S p ∧ ∀ n, n < p) ∧
      (Nonempty (Sentence S 2) ↔ ∀ n p, n < p → S p) ∧
      (Nonempty (Sentence S 3) ↔ ∃ n p, n < p ∧ S p) := by
  have large : ArbitrarilyLarge Nat.Prime := fun n => by
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, h, hp⟩
  have n4 : ¬ Nat.Prime 4 := by norm_num
  have e2 : ¬ Nonempty (Sentence Nat.Prime 2) := fun h =>
    n4 ((sentence_says _).2.2.2.1.1 h 3 4 (by norm_num))
  have two : Nonempty (Sentence (· = 2) 3) :=
    (sentence_says _).2.2.2.2.2 ⟨0, 2, by norm_num, rfl⟩
  have few : ¬ ArbitrarilyLarge (· = 2) := fun h => by
    obtain ⟨p, h1, h2⟩ := h 2
    omega
  refine ⟨fun S => (sentence_says S).1, ⟨large, (sentence_says _).1.2 large⟩,
    fun S => (sentence_says S).2.2.1, ⟨not_nonempty_iff.1 e2, by norm_num, n4⟩,
    ⟨(sentence_says _).2.2.2.2.2 ⟨0, 2, by norm_num, Nat.prime_two⟩, two, few⟩, fun i => ⟨?_, ?_⟩,
    fun S => ⟨(sentence_says S).2.1, (sentence_says S).2.2.2⟩⟩
  · intro h
    fin_cases i
    · rfl
    · exact (not_nonempty_iff.2 (sentence_says _).2.2.1 ((h _).2 large)).elim
    · exact (e2 ((h _).2 large)).elim
    · exact (few ((h _).1 two)).elim
  · rintro rfl S
    exact (sentence_says S).1

/-- The type `∏ n, ∑ p, (n < p) × P p`, for any types `P p`. -/
abbrev Beyond (P : ℕ → Type u) : Type u := (n : ℕ) → Σ p : ℕ, PLift (n < p) × P p

/-- Option 0: a number larger than `1000` with an element of `P`. -/
def beyondThousand {P : ℕ → Type u} (h : Beyond P) : Σ p : ℕ, PLift (1000 < p) × P p := h 1000

/-- Option 2: the first members together are a function, and `f n` is always larger than `n` and has an
element of `P`. -/
def answers {P : ℕ → Type u} (h : Beyond P) :
    Σ f : ℕ → ℕ, (n : ℕ) → PLift (n < f n) × P (f n) :=
  ⟨fun n => (h n).1, fun n => (h n).2⟩

/-- Option 3: the proof that the number given for `1000` is prime. -/
def proofForThousand {P : ℕ → Type u} (h : Beyond P) : P (h 1000).1 := (h 1000).2.2

/-- A search. If the property `S` can be decided for each number, then every `h` can be turned into
another function whose values are always the *next* number with the property. The type of `h` promises
nothing of the kind for the values of `h` itself. (The function is computed; only Lean's proofs about the
search `Nat.find` use an axiom.) -/
def next {S : ℕ → Prop} [DecidablePred S] (h : Beyond fun p => PLift (S p)) (n : ℕ) :
    Σ p : ℕ, PLift (n < p) × PLift (S p) × PLift (∀ q, n < q → q < p → ¬ S q) :=
  have ex : ∃ p, n < p ∧ S p := ⟨(h n).1, (h n).2.1.down, (h n).2.2.down⟩
  ⟨Nat.find ex, ⟨(Nat.find_spec ex).1⟩, ⟨(Nat.find_spec ex).2⟩,
    ⟨fun _ h1 h2 hq => Nat.find_min ex h2 ⟨h1, hq⟩⟩⟩

/-- Drill `dev.logic.objects.dependent.each-its-own/what-is-delivered`. For every `h`, the options 0, 2
and 3 are read off by `beyondThousand`, `answers` and `proofForThousand`, which only take `h` apart and use
no axiom; what they return is the number `(h 1000).1`, the function `n ↦ (h n).1` and the last member of
`h 1000`. Such `h` exist. Option 1: there is an `h` that never returns the prime number `2`. Option 4: there
is an `h` whose number for `1000` is not the smallest prime number larger than `1000`, so for this `h` there
is no proof that it is; there is even one `h` that misses the smallest for every `n`. There is also an `h`
whose value always is the smallest, for `1000` too, so the type does not exclude it either. -/
theorem what_is_delivered :
    (∀ (P : ℕ → Type u) (h : Beyond P), (beyondThousand h).1 = (h 1000).1 ∧
      (∀ n, (answers h).1 n = (h n).1) ∧ proofForThousand h = (h 1000).2.2) ∧
    (∀ h : Beyond fun p => PLift p.Prime,
      (1000 < (beyondThousand h).1 ∧ (beyondThousand h).1.Prime) ∧
      (∀ n, n < (answers h).1 n ∧ ((answers h).1 n).Prime) ∧ (h 1000).1.Prime) ∧
    (∃ h : Beyond fun p => PLift p.Prime, Nat.Prime 2 ∧ ∀ n, (h n).1 ≠ 2) ∧
    ((∃ h : Beyond fun p => PLift p.Prime, ¬ IsLeast {p | 1000 < p ∧ p.Prime} (h 1000).1) ∧
      ∃ h : Beyond fun p => PLift p.Prime, ∀ n, ¬ IsLeast {p | n < p ∧ p.Prime} (h n).1) ∧
    ∃ h : Beyond fun p => PLift p.Prime, ∀ n, IsLeast {p | n < p ∧ p.Prime} (h n).1 := by
  have large : ∀ n : ℕ, ∃ p, n < p ∧ p.Prime := fun n => by
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, h, hp⟩
  have far : ∀ n : ℕ, ∃ p, n < p ∧ p.Prime ∧ ∃ q, q.Prime ∧ n < q ∧ q < p := fun n => by
    obtain ⟨q, h1, hq⟩ := large n
    obtain ⟨p, h2, hp⟩ := large q
    exact ⟨p, h1.trans h2, hp, q, hq, h1, h2⟩
  choose f f1 f2 using large
  choose g g1 g2 g3 using far
  let h0 : Beyond fun p => PLift p.Prime := fun n => ⟨f n, ⟨f1 n⟩, ⟨f2 n⟩⟩
  let h1 : Beyond fun p => PLift p.Prime := fun n => ⟨g n, ⟨g1 n⟩, ⟨g2 n⟩⟩
  have miss : ∀ n, ¬ IsLeast {p | n < p ∧ p.Prime} (h1 n).1 := fun n hl => by
    obtain ⟨q, hq, hn, hl'⟩ := g3 n
    exact absurd (hl.2 ⟨hn, hq⟩) (not_le.2 hl')
  refine ⟨fun P h => ⟨rfl, fun _ => rfl, rfl⟩, fun h => ⟨⟨(h 1000).2.1.down, (h 1000).2.2.down⟩,
    fun n => ⟨(h n).2.1.down, (h n).2.2.down⟩, (h 1000).2.2.down⟩,
    ⟨fun n => ⟨f (n + 2), ⟨by have := f1 (n + 2); omega⟩, ⟨f2 _⟩⟩, Nat.prime_two, fun n => ?_⟩,
    ⟨⟨h1, miss 1000⟩, h1, miss⟩,
    ⟨fun n => ⟨(next h0 n).1, (next h0 n).2.1, (next h0 n).2.2.1⟩, fun n =>
      ⟨⟨(next h0 n).2.1.down, (next h0 n).2.2.1.down⟩, fun q ⟨hn, hq⟩ => ?_⟩⟩⟩
  · have := f1 (n + 2)
    change f (n + 2) ≠ 2
    omega
  · exact not_lt.1 fun hl => (next h0 n).2.2.2.down q hn hl hq

/-! ### What can be found -/

/-- `¬X`: the type of functions from `X` to the empty type. -/
abbrev Not' (X : Type u) : Type u := X → Empty

/-- Option 0: an example against `B`, applied to a claimed proof for all, gives a contradiction. -/
def exampleAgainst {A : Type u} {B : A → Type v} (q : Σ x, Not' (B x)) : Not' ((x : A) → B x) :=
  fun f => q.2 (f q.1)

/-- Option 1, with its way back: "no example" and "each one refuted" are the same function, once of a pair
and once of two arguments. -/
def noExample {A : Type u} (B : A → Type v) : Not' (Σ x, B x) ≃ ((x : A) → Not' (B x)) where
  toFun n x b := n ⟨x, b⟩
  invFun g p := g p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Option 3: one `y` that serves for every `x` serves for each. -/
def oneForAll {A : Type u} {E : Type v} {R : A → E → Type w} (q : Σ y, (x : A) → R x y) :
    (x : A) → Σ y, R x y :=
  fun x => ⟨q.1, q.2 x⟩

/-- A function for option 2 that works for all types. -/
abbrev NotEvery : Type (u + 1) :=
  (A : Type u) → (B : A → Type u) → Not' ((x : A) → B x) → Σ x, Not' (B x)

/-- The law "this or not this", as a function that hands over one of the two. -/
abbrev ThisOrNot : Type (u + 1) := (X : Type u) → X ⊕ Not' X

/-- From a function for option 2 one makes the law "this or not this". Take for `A` the type `X ⊕ ¬X`, and
for `B` always the empty type: the function has to hand over an element of `A`. -/
def lawOfNotEvery (F : NotEvery.{u}) : ThisOrNot.{u} := fun X =>
  (F (X ⊕ Not' X) (fun _ => PEmpty) fun n =>
    (n (.inr fun x => (n (.inl x)).elim)).elim).1

/-- With the law "this or not this" there is a function for option 2. -/
def notEveryOfLaw (E : ThisOrNot.{u}) : NotEvery.{u} := fun _ B n =>
  match E (Σ x, Not' (B x)) with
  | .inl q => q
  | .inr m => (n fun x => match E (B x) with
      | .inl b => b
      | .inr c => (m ⟨x, c⟩).elim).elim

/-- For a basic type `X`, the case `A = X` and `B(x) = 0` of option 2 is the type
`((X → 0) → 0) → X × (0 → 0)`. By the rules for terms no term has it. -/
theorem no_term (i : ℕ) :
    ¬ ∃ t, Has [] t (.arr (Ty.base i).not.not (.prod (.base i) (.arr .zero .zero))) := by
  rintro ⟨t, h⟩
  have h1 := sound_empty (fun _ => (1 : Fin 3)) (deduce h)
  simp only [Ty.not, form, val] at h1
  exact absurd h1 (by decide)

/-- Drill `dev.logic.objects.dependent.each-its-own/laws-with-functions`. For all types `A`, `E` and all
families the functions for the options 0, 1 and 3 are written down: `exampleAgainst`, `noExample` (which
can be undone) and `oneForAll`. They use no axiom of Lean at all, so not the law "this or not this".
Option 2: a function that works for all types would give a function that for every type `X` hands over
an element of `X` or one of `¬X` (`lawOfNotEvery`), and from such a function one gets it back
(`notEveryOfLaw`); both ways use no axiom. And for a basic type `X` the case `A = X`, `B(x) = 0` has no
term by the rules for functions, pairs and "or" (`no_term`). Option 4: if `R(x, y)` says that `x` and `y`
are equal, then for each type the first type has an element, and for a type with two different elements
the second has none; so there is no function for all types, with or without that law. (For a type with one
element both have an element.) -/
theorem laws_with_functions :
    (∀ (A : Type u) (B : A → Type v) (q : Σ x, Not' (B x)) (f : (x : A) → B x),
      exampleAgainst q f = q.2 (f q.1)) ∧
    (∀ (A : Type u) (B : A → Type v) (n : Not' (Σ x, B x)) (x : A) (b : B x),
      noExample B n x b = n ⟨x, b⟩) ∧
    (∀ (A : Type u) (E : Type v) (R : A → E → Type w) (q : Σ y, (x : A) → R x y) (x : A),
      oneForAll q x = ⟨q.1, q.2 x⟩) ∧
    (Nonempty (NotEvery.{u} → ThisOrNot.{u}) ∧ Nonempty (ThisOrNot.{u} → NotEvery.{u}) ∧
      ∀ i : ℕ, ¬ ∃ t, Has [] t (.arr (Ty.base i).not.not (.prod (.base i) (.arr .zero .zero)))) ∧
    (∀ A : Type u, Nonempty ((x : A) → Σ y : A, PLift (x = y)) ∧
      ((∃ a b : A, a ≠ b) → IsEmpty (Σ y : A, (x : A) → PLift (x = y)))) ∧
    IsEmpty ((A E : Type u) → (R : A → E → Type u) → ((x : A) → Σ y, R x y) →
      Σ y, (x : A) → R x y) ∧
    Nonempty (Σ y : Unit, (x : Unit) → PLift (x = y)) := by
  have e4 : ∀ A : Type u, (∃ a b : A, a ≠ b) → IsEmpty (Σ y : A, (x : A) → PLift (x = y)) := by
    rintro A ⟨a, b, hab⟩
    exact ⟨fun q => hab ((q.2 a).down.trans (q.2 b).down.symm)⟩
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    ⟨⟨lawOfNotEvery⟩, ⟨notEveryOfLaw⟩, no_term⟩, fun A => ⟨⟨fun x => ⟨x, ⟨rfl⟩⟩⟩, e4 A⟩,
    ⟨fun F => ?_⟩, ⟨⟨(), fun _ => ⟨rfl⟩⟩⟩⟩
  have q := F (ULift.{u} Bool) (ULift.{u} Bool) (fun x y => ULift.{u} (PLift (x = y)))
    fun x => ⟨x, ⟨⟨rfl⟩⟩⟩
  have h : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
    (q.2 _).down.down.trans (q.2 _).down.down.symm
  exact Bool.noConfusion (congrArg ULift.down h)

/-- An endless sequence of noughts and ones, `s 1, s 2, s 3, …`; `true` is the one. -/
abbrev Seq : Type := ℕ+ → Bool

/-- The answer is given after finitely many members have been read: for each sequence there are finitely
many places such that every sequence with the same members there gets the same answer. The places may
depend on the sequence. -/
def FinitelyRead (ans : Seq → Bool) : Prop :=
  ∀ s, ∃ F : Finset ℕ+, ∀ t : Seq, (∀ i ∈ F, t i = s i) → ans t = ans s

/-- There is a machine that gives the right answer to the question `Q` for every sequence, each time after
it has read finitely many members. -/
def HasMachine (Q : Seq → Prop) : Prop :=
  ∃ ans : Seq → Bool, FinitelyRead ans ∧ ∀ s, ans s = true ↔ Q s

/-- Among the members at the places in `F` there are more ones than noughts. -/
def MoreOnes (F : Finset ℕ+) (s : Seq) : Prop :=
  (F.filter fun i => s i = false).card < (F.filter fun i => s i = true).card

/-- The five questions. -/
def Question : Fin 5 → Seq → Prop :=
  ![fun s => s 1 = s 2,
    fun s => ∃ i, s i = true,
    fun s => s 5 = true ∨ s 7 = true,
    fun s => MoreOnes (Finset.Icc 1 1000000) s,
    fun s => {i | s i = true}.Finite]

/-- If the question concerns only certain finitely many places, known beforehand, there is a machine. -/
theorem machine_of_places (Q : Seq → Prop) (F : Finset ℕ+)
    (h : ∀ s t : Seq, (∀ i ∈ F, t i = s i) → (Q t ↔ Q s)) : HasMachine Q := by
  classical
  exact ⟨fun s => decide (Q s), fun s => ⟨F, fun t ht => decide_eq_decide.2 (h s t ht)⟩,
    fun s => decide_eq_true_iff⟩

/-- If after each finite set of noughts one can go on so that the right answer is another one than for
`0, 0, 0, …`, there is no machine. -/
theorem no_machine (Q : Seq → Prop)
    (h : ∀ F : Finset ℕ+, ∃ t : Seq, (∀ i ∈ F, t i = false) ∧ ¬ (Q t ↔ Q fun _ => false)) :
    ¬ HasMachine Q := by
  rintro ⟨ans, hf, hq⟩
  obtain ⟨F, hF⟩ := hf fun _ => false
  obtain ⟨t, ht, hn⟩ := h F
  exact hn (by rw [← hq, ← hq, hF t ht])

/-- Drill `dev.logic.objects.dependent.each-its-own/which-can-be-decided`. There is a machine exactly for
the questions 0, 2 and 3. For these the answer depends on certain finitely many places that are the same
for all sequences. For the other two: whatever finite set of places has been read in `0, 0, 0, …`, there
is a sequence with noughts at these places and a `1` somewhere, and one with noughts there and infinitely
many ones, while `0, 0, 0, …` itself has no `1`, and so only finitely many. -/
theorem which_can_be_decided :
    (∀ i, HasMachine (Question i) ↔ i = 0 ∨ i = 2 ∨ i = 3) ∧
    (∀ i, i = 0 ∨ i = 2 ∨ i = 3 → ∃ F : Finset ℕ+, ∀ s t : Seq, (∀ j ∈ F, t j = s j) →
      (Question i t ↔ Question i s)) ∧
    (¬ Question 1 (fun _ => false) ∧ Question 4 fun _ => false) ∧
    ∀ F : Finset ℕ+, (∃ t : Seq, (∀ j ∈ F, t j = false) ∧ Question 1 t) ∧
      ∃ t : Seq, (∀ j ∈ F, t j = false) ∧ ¬ Question 4 t := by
  have more : ∀ (F : Finset ℕ+) (s t : Seq), (∀ j ∈ F, t j = s j) →
      (MoreOnes F t ↔ MoreOnes F s) := by
    intro F s t h
    have e : ∀ b, (F.filter fun i => t i = b) = F.filter fun i => s i = b :=
      fun b => Finset.filter_congr fun i hi => by rw [h i hi]
    rw [MoreOnes, MoreOnes, e, e]
  have pl : ∀ i, i = 0 ∨ i = 2 ∨ i = 3 → ∃ F : Finset ℕ+, ∀ s t : Seq, (∀ j ∈ F, t j = s j) →
      (Question i t ↔ Question i s) := by
    rintro i (rfl | rfl | rfl)
    · refine ⟨{1, 2}, fun s t h => ?_⟩
      change t 1 = t 2 ↔ s 1 = s 2
      rw [h 1 (by simp), h 2 (by simp)]
    · refine ⟨{5, 7}, fun s t h => ?_⟩
      change (t 5 = true ∨ t 7 = true) ↔ (s 5 = true ∨ s 7 = true)
      rw [h 5 (by simp), h 7 (by simp)]
    · exact ⟨Finset.Icc 1 1000000, more _⟩
  have z1 : ¬ Question 1 (fun _ => false) := by
    rintro ⟨i, h⟩
    exact Bool.false_ne_true h
  have z4 : Question 4 (fun _ => false) := by
    exact Set.finite_empty.subset fun i h => Bool.false_ne_true h
  have go : ∀ F : Finset ℕ+, ∃ t : Seq, (∀ j ∈ F, t j = false) ∧ Question 1 t ∧ ¬ Question 4 t := by
    intro F
    have inf : ¬ {i | (decide (i ∉ F)) = true}.Finite := by
      intro h
      exact F.finite_toSet.infinite_compl (h.subset fun i hi => decide_eq_true hi)
    refine ⟨fun i => decide (i ∉ F), fun j hj => by simp [hj], ?_, inf⟩
    obtain ⟨i, hi⟩ := Set.Infinite.nonempty inf
    exact ⟨i, hi⟩
  refine ⟨fun i => ⟨fun h => ?_, fun h => ?_⟩, pl, ⟨z1, z4⟩, fun F => ?_⟩
  · by_contra hn
    have : i = 1 ∨ i = 4 := by fin_cases i <;> simp at hn ⊢
    refine no_machine _ (fun F => ?_) h
    obtain ⟨t, ht, h1, h4⟩ := go F
    rcases this with rfl | rfl
    · exact ⟨t, ht, fun e => z1 (e.1 h1)⟩
    · exact ⟨t, ht, fun e => h4 (e.2 z4)⟩
  · obtain ⟨F, hF⟩ := pl i h
    exact machine_of_places _ F hF
  · obtain ⟨t, ht, h1, h4⟩ := go F
    exact ⟨⟨t, ht, h1⟩, t, ht, h4⟩

/-- Choice for nothing, with its way back: `h` is separated into the function of the first members and the
function of the second members. -/
def separate {A : Type u} {E : Type v} (R : A → E → Type w) :
    ((x : A) → Σ y, R x y) ≃ Σ f : A → E, (x : A) → R x (f x) where
  toFun h := ⟨fun x => (h x).1, fun x => (h x).2⟩
  invFun k x := ⟨k.1 x, k.2 x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The axiom of choice for sets, in the form of the drill: it is only known that for each `x` there is a
suitable `y`, and there shall be a function. -/
def ChoiceForSets : Prop :=
  ∀ (A E : Type) (R : A → E → Prop), (∀ x, ∃ y, R x y) → ∃ f : A → E, ∀ x, R x (f x)

/-- Diaconescu's argument: from choice for sets follows "`p` or not `p`" for every sentence `p`. Lean's own
axiom of choice is not used. -/
theorem this_or_not_of_choice (h : ChoiceForSets) (p : Prop) : p ∨ ¬ p := by
  obtain ⟨f, hf⟩ := h {S : Bool → Prop // ∃ b, S b} Bool (fun S b => S.1 b) fun S => S.2
  let U : {S : Bool → Prop // ∃ b, S b} := ⟨fun b => b = true ∨ p, true, .inl rfl⟩
  let V : {S : Bool → Prop // ∃ b, S b} := ⟨fun b => b = false ∨ p, false, .inl rfl⟩
  have key : p → f U = f V := fun hp =>
    congrArg f (Subtype.ext (funext fun b => propext ⟨fun _ => .inr hp, fun _ => .inr hp⟩))
  rcases hf U with hu | hp
  · rcases hf V with hv | hp
    · exact .inr fun hp => Bool.noConfusion (hu.symm.trans ((key hp).trans hv))
    · exact .inl hp
  · exact .inl hp

/-- Drill `dev.logic.objects.dependent.each-its-own/choice-for-nothing`. For all types `A`, `E` and every
family `R`, finite or not, `separate R` takes from `h` the function `x ↦ (h x).1`, an ordinary function
from `A` to `E`, and for each `x` the element `(h x).2` of `R(x, f x)`; it can be undone, and it uses no
axiom. So option 2 is right, and the options 0 and 1 are wrong; an instance with infinitely many `x` is
given. Option 3: if it is only known that for each `x` there is a `y`, then the same sentence is the axiom
of choice, and from it follows "`p` or not `p`" for every sentence `p` (`this_or_not_of_choice`, without
Lean's own axiom of choice), a law that has no proof by the rules for functions, pairs and "or" alone. That
a set of suitable `y` is not empty says the same as "there is a `y`". -/
theorem choice_for_nothing :
    (∀ (A : Type u) (E : Type v) (R : A → E → Type w) (h : (x : A) → Σ y, R x y),
      (∀ x, (separate R h).1 x = (h x).1) ∧ (∀ x, (separate R h).2 x = (h x).2) ∧
        (separate R).symm (separate R h) = h) ∧
    (Infinite ℕ ∧ Nonempty ((n : ℕ) → Σ p : ℕ, PLift (n < p))) ∧
    (ChoiceForSets → ∀ p : Prop, p ∨ ¬ p) ∧
    (∀ i : ℕ, ¬ ∃ t : Tm, Has [] t (.sum (.base i) (Ty.base i).not)) ∧
    ∀ (E : Type v) (S : E → Prop), {y | S y}.Nonempty ↔ ∃ y, S y :=
  ⟨fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl, rfl⟩,
    ⟨inferInstance, ⟨fun n => ⟨n + 1, ⟨n.lt_succ_self⟩⟩⟩⟩, this_or_not_of_choice,
    heyting_complete.{0}.2.2.2, fun _ _ => Iff.rfl⟩

end Arche.Drills.Items.EachItsOwn
