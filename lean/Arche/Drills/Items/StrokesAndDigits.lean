import Arche.Lessons.First.W1Types.SetsNotUnivalent
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.StrokesAndDigits

/-!
Certificates for the drills of `library/drills/dev.logic.objects.univalence.strokes-and-digits.yaml`.

The first three drills speak only of bijections and operations. The other three speak of universes. For
them a universe is a `Reading` from the certificate of the atom `logic.typed.univalence`: names of
types, a type `Id A B` of proofs of `A = B` with values in `Type`, and the rule J for a class of
admissible families. That a universe is univalent is always a hypothesis, `R.Univalent`, and never an
axiom. It can be met: `SmallSets.reading` is the universe of the sets of natural numbers in which the
proofs of `A = B` are the bijections from `A` to `B`.
-/

open Arche.Lessons.First.W1Types.Univalence
open Arche.Lessons.First.W1Types.SetsNotUnivalent (Elts eqU eqvU setsNotUnivalent)
open Arche.Lessons.TypesAndTruth.SetModel

universe u v w t

/-! ### Carrying over -/

/-- The numbers `1, 2, 3, …` -/
abbrev FromOne : Type := {n : ℕ // 1 ≤ n}

/-- `f(a) = a + 1`, from `0, 1, 2, …` to `1, 2, 3, …` -/
def next (a : ℕ) : FromOne := ⟨a + 1, Nat.le_add_left 1 a⟩

/-- Drill `dev.logic.objects.univalence.strokes-and-digits/carried-addition`. The function `f` is a
bijection, and there is exactly one operation `m'` with `m'(f(a), f(b)) = f(a + b)`. For it
`m'(3, 4) = 6`, `m'(1, 5) = 5`, and `m'(e, y) = y` holds for all `y` exactly if `e = 1`, which is `f(0)`.
In general `m'(x, y) = x + y - 1`, so `m'` is never the usual addition. -/
theorem carried_addition :
    Function.Bijective next ∧
    (∃! m' : FromOne → FromOne → FromOne, ∀ a b, m' (next a) (next b) = next (a + b)) ∧
    ∀ m' : FromOne → FromOne → FromOne, (∀ a b, m' (next a) (next b) = next (a + b)) →
      m' ⟨3, by decide⟩ ⟨4, by decide⟩ = ⟨6, by decide⟩ ∧
      m' ⟨1, by decide⟩ ⟨5, by decide⟩ = ⟨5, by decide⟩ ∧
      (∀ e, (∀ y, m' e y = y) ↔ e = ⟨1, by decide⟩) ∧
      next 0 = ⟨1, by decide⟩ ∧
      (∀ x y, (m' x y : ℕ) = x + y - 1) ∧
      ∀ x y, (m' x y : ℕ) ≠ x + y := by
  have sur : ∀ x : FromOne, ∃ a, next a = x := fun ⟨x, hx⟩ =>
    ⟨x - 1, Subtype.ext (Nat.sub_add_cancel hx)⟩
  have gen : ∀ m' : FromOne → FromOne → FromOne, (∀ a b, m' (next a) (next b) = next (a + b)) →
      ∀ x y, (m' x y : ℕ) = x + y - 1 := fun m' h x y => by
    obtain ⟨a, rfl⟩ := sur x
    obtain ⟨b, rfl⟩ := sur y
    rw [h]
    simp only [next]
    omega
  refine ⟨⟨fun a b h => ?_, sur⟩,
    ⟨fun x y => ⟨x + y - 1, by have := x.2; have := y.2; omega⟩, fun a b => ?_, fun m h => ?_⟩,
    fun m' h => ⟨h 2 3, h 0 4, fun e => ⟨fun he => ?_, ?_⟩, rfl, gen m' h, fun x y => ?_⟩⟩
  · have := congrArg Subtype.val h
    simp only [next] at this
    omega
  · apply Subtype.ext
    simp only [next]
    omega
  · funext x y
    exact Subtype.ext (gen m h x y)
  · have h1 := gen m' h e ⟨1, le_rfl⟩
    rw [he] at h1
    apply Subtype.ext
    simp only at h1 ⊢
    omega
  · rintro rfl y
    have := gen m' h ⟨1, le_rfl⟩ y
    apply Subtype.ext
    simp only at this ⊢
    omega
  · have := gen m' h x y
    have := x.2
    omega

/-- The four sentences of the drill `what-is-carried` about an operation `m` on a set in which one
element has the name `0` -/
def Law {A : Type u} (zero : A) (m : A → A → A) : Fin 4 → Prop :=
  ![∀ x y, m x y = m y x, ∃ e, ∀ x, m e x = x, ∀ x, m zero x = x, ∀ x, m x x = x]

/-- The sentence is carried over along every bijection between two sets of numbers that both contain
the number `0`. -/
def Carried (i : Fin 4) : Prop :=
  ∀ (A B : Set ℕ) (hA : 0 ∈ A) (hB : 0 ∈ B) (f : A → B), Function.Bijective f →
    ∀ (m : A → A → A) (m' : B → B → B), (∀ a a', m' (f a) (f a') = f (m a a')) →
      Law ⟨0, hA⟩ m i → Law ⟨0, hB⟩ m' i

/-- The laws that are carried over along a bijection between any two types -/
theorem carry {A : Type u} {B : Type v} {zA : A} {zB : B} (f : A → B) (hf : Function.Bijective f)
    (m : A → A → A) (m' : B → B → B) (h : ∀ a a', m' (f a) (f a') = f (m a a')) :
    (Law zA m 0 → Law zB m' 0) ∧ (Law zA m 1 → Law zB m' 1) ∧ (Law zA m 3 → Law zB m' 3) ∧
    (Law zA m 2 → ∀ y, m' (f zA) y = y) ∧ (f zA = zB → Law zA m 2 → Law zB m' 2) := by
  have n : Law zA m 2 → ∀ y, m' (f zA) y = y := fun k y => by
    obtain ⟨a, rfl⟩ := hf.2 y
    rw [h, show m zA a = a from k a]
  refine ⟨fun k x y => ?_, fun ⟨e, he⟩ => ⟨f e, fun y => ?_⟩, fun k x => ?_, n, ?_⟩
  · obtain ⟨a, rfl⟩ := hf.2 x
    obtain ⟨b, rfl⟩ := hf.2 y
    rw [h, h, show m a b = m b a from k a b]
  · obtain ⟨a, rfl⟩ := hf.2 y
    rw [h, he]
  · obtain ⟨a, rfl⟩ := hf.2 x
    rw [h, show m a a = a from k a]
  · rintro rfl
    exact n

/-- Drill `dev.logic.objects.univalence.strokes-and-digits/what-is-carried`. For sets of natural numbers
exactly the sentences 0, 1 and 3 are carried over. These three are carried over between any two types,
whichever elements have the name `0`. Of the sentence 2 it is carried over that `f(0)` is neutral, and so
the sentence itself if `f(0) = 0`. -/
theorem what_is_carried :
    (∀ i, Carried i ↔ i = 0 ∨ i = 1 ∨ i = 3) ∧
    ∀ (A : Type u) (B : Type v) (zA : A) (zB : B) (f : A → B), Function.Bijective f →
      ∀ (m : A → A → A) (m' : B → B → B), (∀ a a', m' (f a) (f a') = f (m a a')) →
        (Law zA m 0 → Law zB m' 0) ∧ (Law zA m 1 → Law zB m' 1) ∧ (Law zA m 3 → Law zB m' 3) ∧
        (Law zA m 2 → ∀ y, m' (f zA) y = y) ∧ (f zA = zB → Law zA m 2 → Law zB m' 2) := by
  have no : ¬ Carried 2 := fun h => by
    -- on `{0, 1}` the larger of two numbers; the exchange of `0` and `1` carries it to the smaller one
    let A : Set ℕ := {n | n < 2}
    let f : A → A := fun a => ⟨1 - a.1, by change 1 - a.1 < 2; omega⟩
    have ff : ∀ a, f (f a) = a := fun a => Subtype.ext (by
      have : a.1 < 2 := a.2
      change 1 - (1 - a.1) = a.1
      omega)
    have := h A A (by change 0 < 2; decide) (by change 0 < 2; decide) f
      ⟨Function.LeftInverse.injective ff, Function.RightInverse.surjective ff⟩
      (fun a b => ⟨max a.1 b.1, show max a.1 b.1 < 2 from max_lt a.2 b.2⟩)
      (fun a b => ⟨min a.1 b.1, (min_le_left a.1 b.1).trans_lt a.2⟩)
      (fun a b => Subtype.ext (by
        change min (1 - a.1) (1 - b.1) = 1 - max a.1 b.1
        omega))
      (fun x => Subtype.ext (Nat.zero_max x.1)) ⟨1, by change 1 < 2; decide⟩
    exact absurd (congrArg Subtype.val this) (by change ¬ min 0 1 = 1; decide)
  refine ⟨fun i => ⟨fun h => ?_, ?_⟩,
    fun _ _ _ _ f hf m m' h => carry f hf m m' h⟩
  · fin_cases i
    · simp
    · simp
    · exact (no h).elim
    · simp
  · rintro (rfl | rfl | rfl) A B hA hB f hf m m' h
    exacts [(carry f hf m m' h).1, (carry f hf m m' h).2.1, (carry f hf m m' h).2.2.1]

/-! ### What is left to prove -/

/-- The numbers written with strokes: rows of strokes. They are added by `++`, pushing together. -/
abbrev Strokes : Type := List Unit

/-- The numbers written with noughts and ones: rows of digits `0`, `1`, the last digit of the number
first, that do not end with a needless `0`. Zero is the empty row. -/
abbrev Digits : Type := {l : List ℕ // (∀ d ∈ l, d < 2) ∧ ∀ h : l ≠ [], l.getLast h ≠ 0}

/-- The dictionary from strokes to digits -/
def dictionary : Strokes ≃ Digits where
  toFun a := ⟨Nat.digits 2 a.length, fun _ h => Nat.digits_lt_base (by decide) h, fun h =>
    Nat.getLast_digit_ne_zero 2 (Nat.digits_ne_nil_iff_ne_zero.1 h)⟩
  invFun l := List.replicate (Nat.ofDigits 2 l.1) ()
  left_inv a := by
    apply List.ext_getElem <;> simp [Nat.ofDigits_digits]
  right_inv l := Subtype.ext (by
    simpa using Nat.digits_ofDigits 2 (by decide) l.1 l.2.1 l.2.2)

/-- Drill `dev.logic.objects.univalence.strokes-and-digits/what-is-left`. The first part is option 3: if
`s(f(a), f(b)) = f(m(a, b))` for all `a` and `b`, then the commutative law for `m` gives the one for `s`,
the associative law too, and `s` is the only such operation. The other parts are about the addition of
rows of strokes and *every* way `f` to write numbers that can be translated back. The law holds for
strokes. But there is an `s` for which it fails (option 0), namely taking away; one for which it fails
though all doublings are right (option 1); and, for every `N`, one for which it fails though the results
are right for all numbers up to `N` (option 2, with `N` a million). Noughts and ones are such a way to
write numbers. -/
theorem what_is_left :
    (∀ (A : Type u) (B : Type v) (f : A ≃ B) (m : A → A → A) (s : B → B → B),
      (∀ a b, s (f a) (f b) = f (m a b)) →
        ((∀ a b, m a b = m b a) → ∀ x y, s x y = s y x) ∧
        ((∀ a b c, m (m a b) c = m a (m b c)) → ∀ x y z, s (s x y) z = s x (s y z)) ∧
        ∀ s' : B → B → B, (∀ a b, s' (f a) (f b) = f (m a b)) → s' = s) ∧
    (∀ a b : Strokes, a ++ b = b ++ a) ∧
    (∀ (B : Type v) (f : Strokes ≃ B),
      (∃ s : B → B → B, (∀ a b : Strokes, s (f a) (f b) = f (a.drop b.length)) ∧
        ¬ ∀ x y, s x y = s y x) ∧
      (∃ s : B → B → B, (∀ a, s (f a) (f a) = f (a ++ a)) ∧ ¬ ∀ x y, s x y = s y x) ∧
      ∀ N : ℕ, ∃ s : B → B → B,
        (∀ a b : Strokes, a.length ≤ N → b.length ≤ N → s (f a) (f b) = f (a ++ b)) ∧
        ¬ ∀ x y, s x y = s y x) ∧
    Nonempty (Strokes ≃ Digits) := by
  refine ⟨fun A B f m s h => ⟨fun k x y => ?_, fun k x y z => ?_, fun s' h' => ?_⟩, fun a b => ?_,
    fun B f => ?_, ⟨dictionary⟩⟩
  · obtain ⟨a, rfl⟩ := f.surjective x
    obtain ⟨b, rfl⟩ := f.surjective y
    rw [h, h, k]
  · obtain ⟨a, rfl⟩ := f.surjective x
    obtain ⟨b, rfl⟩ := f.surjective y
    obtain ⟨c, rfl⟩ := f.surjective z
    rw [h, h, h, h, k]
  · funext x y
    obtain ⟨a, rfl⟩ := f.surjective x
    obtain ⟨b, rfl⟩ := f.surjective y
    rw [h, h']
  · apply List.ext_getElem <;> simp [Nat.add_comm]
  · -- an operation `g` on strokes that is not commutative gives one on `B`
    have mk : ∀ (g : Strokes → Strokes → Strokes) (a b : Strokes), (g a b).length ≠ (g b a).length →
        ∃ s : B → B → B, (∀ a b, s (f a) (f b) = f (g a b)) ∧ ¬ ∀ x y, s x y = s y x :=
      fun g a b hab => ⟨fun x y => f (g (f.symm x) (f.symm y)), fun a b => by simp, fun h => by
        have := h (f a) (f b)
        simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at this
        exact hab (congrArg List.length this)⟩
    refine ⟨mk (fun a b => a.drop b.length) [()] [] (by decide), ?_, fun N => ?_⟩
    · obtain ⟨s, h, k⟩ := mk (fun a b => if a.length = b.length then a ++ b else a) [()] [] (by decide)
      exact ⟨s, fun a => by rw [h, ite_eq_left rfl], k⟩
    · obtain ⟨s, h, k⟩ := mk (fun a b => if a.length ≤ N ∧ b.length ≤ N then a ++ b else a)
        (List.replicate (N + 1) ()) [] (by simp)
      exact ⟨s, fun a b ha hb => by rw [h, ite_eq_left ⟨ha, hb⟩], k⟩

/-! ### Equal in this way -/

/-- An equivalence with its data and a bijection are the same. -/
def eqvEquiv (A : Type u) (B : Type v) : Eqv A B ≃ (A ≃ B) where
  toFun e := ⟨e.f, e.g, e.gf, fun b => by rw [e.g_eq_h, e.fh]⟩
  invFun q := ⟨q, q.symm, q.symm, q.symm_apply_apply, q.apply_symm_apply⟩
  left_inv _ := Eqv.ext_f rfl
  right_inv _ := rfl

/-- In a univalent universe the proofs of `A = B` correspond exactly to the bijections from `A` to `B`,
and carrying along a proof is applying the bijection. -/
theorem proofs (R : Reading.{u, v, w, t}) (ua : R.Univalent) (A B : R.U) :
    ∃ e : R.Id A B ≃ (R.El A ≃ R.El B), ∀ p a, e p a = R.tr R.elFam p a := by
  obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := ua A B
  have bij : Function.Bijective (R.eqv (A := A) (B := B)) :=
    ⟨Function.LeftInverse.injective hg, Function.RightInverse.surjective hh⟩
  exact ⟨(Equiv.ofBijective _ bij).trans (eqvEquiv _ _), fun p a => congrFun (R.eqv_f p) a⟩

/-- Drill `dev.logic.objects.univalence.strokes-and-digits/count-proofs`. In every univalent universe:
if `A` has 4 elements, `A = A` has 24 proofs; if `A` has 2 and `B` has 3 elements, `A = B` has none; if
both have 1 element, `A = B` has one, and there is only one function from `A` to `B`. Two proofs are the
same exactly if they carry every element to the same. There is a univalent universe with types of 1, 2, 3
and 4 elements. -/
theorem count_proofs :
    (∀ R : Reading.{u, v, w, t}, R.Univalent →
      (∀ A : R.U, Nat.card (R.El A) = 4 → Nat.card (R.Id A A) = 24) ∧
      (∀ A B : R.U, Nat.card (R.El A) = 2 → Nat.card (R.El B) = 3 →
        IsEmpty (R.Id A B) ∧ Nat.card (R.Id A B) = 0) ∧
      (∀ A B : R.U, Nat.card (R.El A) = 1 → Nat.card (R.El B) = 1 →
        Nat.card (R.Id A B) = 1 ∧ Nat.card (R.El A → R.El B) = 1) ∧
      ∀ (A B : R.U) (p q : R.Id A B), p = q ↔ ∀ a, R.tr R.elFam p a = R.tr R.elFam q a) ∧
    ∃ R : Reading.{0, 0, 0, 0}, R.Univalent ∧ ∀ n : ℕ, ∃ A : R.U, Nat.card (R.El A) = n := by
  refine ⟨fun R ua => ⟨fun A h => ?_, fun A B hA hB => ?_, fun A B hA hB => ?_, fun A B p q => ?_⟩,
    SmallSets.reading, SmallSets.univalent, fun n => ⟨(Set.Iio n : Set ℕ), ?_⟩⟩
  · obtain ⟨e, -⟩ := proofs R ua A A
    have : Finite (R.El A) := Nat.finite_of_card_ne_zero (by omega)
    rw [Nat.card_congr e]
    exact (Nat.card_perm (α := R.El A)).trans (by rw [h]; rfl)
  · obtain ⟨e, -⟩ := proofs R ua A B
    have : IsEmpty (R.Id A B) := ⟨fun p => by
      have := Nat.card_congr (e p)
      omega⟩
    exact ⟨this, Nat.card_of_isEmpty⟩
  · obtain ⟨e, -⟩ := proofs R ua A B
    obtain ⟨_, ⟨a⟩⟩ := Nat.card_eq_one_iff_unique.1 hA
    obtain ⟨_, ⟨b⟩⟩ := Nat.card_eq_one_iff_unique.1 hB
    rw [Nat.card_congr e]
    exact ⟨Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => Equiv.ext fun _ => Subsingleton.elim _ _⟩,
      ⟨⟨fun _ => b, fun _ => a, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩⟩⟩,
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨fun _ => b⟩⟩⟩
  · obtain ⟨e, he⟩ := proofs R ua A B
    refine ⟨fun h _ => h ▸ rfl, fun h => e.injective (Equiv.ext fun a => ?_)⟩
    rw [he, he, h]
  · change Nat.card (Set.Iio n) = n
    simp

/-- The sets of natural numbers with the equality of sets: a proof of `A = B` says that `A` and `B` are
the same set, and there is at most one. Here the rule J holds for *all* families. -/
def plain : Reading.{0, 0, 0, 0} where
  U := Set ℕ
  El A := A
  Id A B := PLift (A = B)
  refl _ := ⟨rfl⟩
  Adm _ _ := Unit
  J {_ d} _ {A B} p := match B, p with | _, ⟨rfl⟩ => d A
  J_refl _ _ := rfl
  Inv _ := True
  J_stat {_} _ d {A B} p := match B, p with | _, ⟨rfl⟩ => d A
  Fam _ := Unit
  elFam := ()
  opFam _ := ()
  admTr _ := ()
  admEqv := ()
  invEqv := trivial
  invOp := trivial

/-- The four sentences of the drill `what-kind`, about all universes `R` -/
def Sentence : Fin 4 → Prop :=
  ![∀ R : Reading.{u, v, w, t}, R.Univalent,
    ∀ R : Reading.{u, v, w, t}, (∀ (A B : R.U) (p q : R.Id A B), p = q) →
      (∃ two : R.U, Nonempty (Bool ≃ R.El two)) → ¬ R.Univalent,
    ∀ (R : Reading.{u, v, w, t}) (A B : R.U), R.Id A B → Nonempty (Eqv (R.El A) (R.El B)),
    ∀ (R : Reading.{u, v, w, t}) (A B : R.U), Nat.card (R.El A) = 1 → Nat.card (R.El B) = 1 →
      Nonempty (R.Id A B)]

/-- Drill `dev.logic.objects.univalence.strokes-and-digits/what-kind`. Exactly the sentences 1 and 2 are
right. The sentences 0 and 3 fail for the sets of natural numbers with the equality of sets: `{0}` and
`{1}` are different. The last two parts say the same about types read as sets of set theory, where `W` is
a set of sets closed under all ways to form types: equations have at most one proof there, no function
from equations to equivalences makes `W` univalent, and `W` contains two different sets with exactly one
element. In a univalent universe two types with exactly one element are equal. -/
theorem what_kind :
    (∀ i, Sentence.{0, 0, 0, 0} i ↔ i = 1 ∨ i = 2) ∧
    (Sentence.{u, v, w, t} 1 ∧ Sentence.{u, v, w, t} 2) ∧
    (∀ R : Reading.{u, v, w, t}, R.Univalent → ∀ A B : R.U,
      Nat.card (R.El A) = 1 → Nat.card (R.El B) = 1 → Nonempty (R.Id A B)) ∧
    (∃ W : ZFSet.{1}, Closed W) ∧
    ∀ W : ZFSet.{v}, Closed W →
      (∀ A B p q, p ∈ eqU W A B → q ∈ eqU W A B → p = q) ∧
      (∀ eqv : ∀ A B : Elts W, Elts (eqU W A.1 B.1) → Elts (eqvU W A.1 B.1),
        ¬ ∀ A B, IsEqv (eqv A B)) ∧
      ∃ A ∈ W, ∃ B ∈ W, (∃! x, x ∈ A) ∧ (∃! x, x ∈ B) ∧ A ≠ B := by
  have s1 : Sentence.{u, v, w, t} 1 := fun R h ⟨two, ⟨b⟩⟩ ua => by
    obtain ⟨p, _, hp⟩ := Reading.step3 ua two b
    exact hp (h _ _ _ _)
  have s1' : Sentence.{0, 0, 0, 0} 1 := fun R h ⟨two, ⟨b⟩⟩ ua => by
    obtain ⟨p, _, hp⟩ := Reading.step3 ua two b
    exact hp (h _ _ _ _)
  have s3 : ¬ Sentence.{0, 0, 0, 0} 3 := fun h => by
    obtain ⟨⟨p⟩⟩ := h plain ({0} : Set ℕ) ({1} : Set ℕ)
      (by change Nat.card ({0} : Set ℕ) = 1; simp) (by change Nat.card ({1} : Set ℕ) = 1; simp)
    exact absurd (Set.singleton_injective p) (by decide)
  have one : ∀ R : Reading.{u, v, w, t}, R.Univalent → ∀ A B : R.U,
      Nat.card (R.El A) = 1 → Nat.card (R.El B) = 1 → Nonempty (R.Id A B) := fun R ua A B hA hB =>
    (Nat.card_eq_one_iff_unique.1 ((count_proofs.1 R ua).2.2.1 A B hA hB).1).2
  refine ⟨fun i => ⟨fun h => ?_, ?_⟩, ⟨s1, fun R A B p => ⟨R.eqv p⟩⟩, one, setsNotUnivalent.{0}.1,
    fun W hW => ⟨fun A B p q hp hq => ?_, (setsNotUnivalent.2.1 W hW).1, ?_⟩⟩
  · fin_cases i
    · exact (s1' plain (fun _ _ ⟨_⟩ ⟨_⟩ => rfl) ⟨({0, 1} : Set ℕ), ⟨SmallSets.two⟩⟩ (h plain)).elim
    · simp
    · simp
    · exact (s3 h).elim
  · rintro (rfl | rfl)
    · exact s1'
    · exact fun R A B p => ⟨R.eqv p⟩
  · have k := (setsNotUnivalent.2.1 W hW).2.2.2.2.1 A B
    rw [((k p).1 hp).2, ((k q).1 hq).2]
  · -- the set for the type `∑ n : N, (n = k)`
    have mem : ∀ k z, z ∈ sigSet Nn.{v} (fun x => eqSet x (num k)) ↔ z = ZFSet.pair (num k) ∅ := by
      intro k z
      rw [mem_sigSet]
      constructor
      · rintro ⟨x, _, y, hy, rfl⟩
        obtain ⟨rfl, rfl⟩ := mem_eqSet.1 hy
        rfl
      · rintro rfl
        exact ⟨_, mem_Nn.2 ⟨k, rfl⟩, ∅, mem_eqSet.2 ⟨rfl, rfl⟩, rfl⟩
    have inW : ∀ k, sigSet Nn.{v} (fun x => eqSet x (num k)) ∈ W := fun k =>
      hW.sig _ hW.nat _ fun x hx => hW.eq _ hW.nat _ hx _ (mem_Nn.2 ⟨k, rfl⟩)
    refine ⟨_, inW 0, _, inW 1, ⟨_, (mem 0 _).2 rfl, fun z => (mem 0 z).1⟩,
      ⟨_, (mem 1 _).2 rfl, fun z => (mem 1 z).1⟩, fun h => ?_⟩
    have h1 := (mem 1 _).1 (h ▸ (mem 0 _).2 rfl)
    exact absurd (num_injective (ZFSet.pair_inj.1 h1).1) (by decide)

/-- What one needs to join proofs with the rule J: the family `(B = Z) → (A = Z)` over the triples
`(A, B, p)` is admissible, and so is the statement that carrying along the joined proof is carrying along
the first and then along the second. -/
structure Joins (R : Reading.{u, v, v, t}) where
  adm : ∀ Z : R.U, R.Adm (fun A B _ => R.Id B Z → R.Id A Z) fun _ q => q
  inv : ∀ Z : R.U, R.Inv fun A B p => ∀ (q : R.Id B Z) (a : R.El A),
    R.tr R.elFam (R.J (adm Z) p q) a = R.tr R.elFam q (R.tr R.elFam p a)

/-- `p · q`, first `p` and then `q`: the rule J, with `refl · q = q` -/
def Joins.comp {R : Reading.{u, v, v, t}} (j : Joins R) {A B Z : R.U} (p : R.Id A B)
    (q : R.Id B Z) : R.Id A Z := R.J (j.adm Z) p q

/-- Carrying along `p · q` is carrying along `p` and then along `q`: the rule J. -/
theorem Joins.tr_comp {R : Reading.{u, v, v, t}} (j : Joins R) {A B Z : R.U} (p : R.Id A B)
    (q : R.Id B Z) (a : R.El A) :
    R.tr R.elFam (j.comp p q) a = R.tr R.elFam q (R.tr R.elFam p a) :=
  R.J_stat (j.inv Z) (fun A q a => by rw [R.J_refl, R.tr_refl]) p q a

/-- Going back along `r` and then forth changes nothing. -/
theorem cancel {A B Z : Set ℕ} (r : A ≃ B) (x : B ≃ Z) : r.symm.trans (r.trans x) = x :=
  Equiv.ext fun a => congrArg x (r.apply_symm_apply a)

/-- In the universe of the sets of natural numbers with the bijections, proofs can be joined. -/
def smallJoins : Joins SmallSets.reading where
  adm (Z : Set ℕ) :=
    { act := fun r s _ f x => r.symm.trans (f (s.trans x))
      act_id := fun _ _ => rfl
      act_comp := fun _ _ _ _ _ _ _ _ => rfl
      elt := fun r => by
        funext x
        exact cancel r x }
  inv (Z : Set ℕ) := by
    intro A B A' B' q q' r s _ _ x a
    erw [SmallSets.tr_eq, SmallSets.tr_eq, SmallSets.tr_eq]
    rfl

/-- Drill `dev.logic.objects.univalence.strokes-and-digits/carried-twice`. Let `two` be a type with
exactly two elements in a univalent universe. There is exactly one proof `p` of `two = two` along which
the two elements are exchanged. For it `p · p` is the trivial proof, and not `p`. There are exactly two
proofs, the trivial one and `p`, so there is no third. The proofs correspond to the bijections of `two`,
joining to doing one after the other and the trivial proof to the identity; so they form a group with two
elements. There is a univalent universe with such a type. -/
theorem carried_twice :
    (∀ (R : Reading.{u, v, v, t}) (j : Joins R), R.Univalent → ∀ (two : R.U) (b : Bool ≃ R.El two),
      (∃! p : R.Id two two, R.tr R.elFam p (b true) = b false ∧ R.tr R.elFam p (b false) = b true) ∧
      (∀ p : R.Id two two, R.tr R.elFam p (b true) = b false → R.tr R.elFam p (b false) = b true →
        j.comp p p = R.refl two ∧ p ≠ R.refl two ∧ j.comp p p ≠ p ∧
        ∀ q : R.Id two two, q = R.refl two ∨ q = p) ∧
      Nat.card (R.Id two two) = 2 ∧
      ∃ e : R.Id two two ≃ Equiv.Perm (R.El two), (∀ p a, e p a = R.tr R.elFam p a) ∧
        (∀ p q, e (j.comp p q) = e q * e p) ∧ e (R.refl two) = 1) ∧
    ∃ (R : Reading.{0, 0, 0, 0}) (_ : Joins R), R.Univalent ∧
      ∃ two : R.U, Nonempty (Bool ≃ R.El two) := by
  refine ⟨fun R j ua two b => ?_, SmallSets.reading, smallJoins, SmallSets.univalent,
    ({0, 1} : Set ℕ), ⟨SmallSets.two⟩⟩
  obtain ⟨e, he⟩ := proofs R ua two two
  have ne : b true ≠ b false := fun h => Bool.noConfusion (b.injective h)
  have ext : ∀ p q : R.Id two two, R.tr R.elFam p (b true) = R.tr R.elFam q (b true) →
      R.tr R.elFam p (b false) = R.tr R.elFam q (b false) → p = q := fun p q h1 h2 =>
    e.injective (Equiv.ext fun x => by
      obtain ⟨c, rfl⟩ := b.surjective x
      rw [he, he]
      cases c <;> assumption)
  have r : ∀ a, R.tr R.elFam (R.refl two) a = a := R.tr_refl R.elFam two
  have all : ∀ p : R.Id two two, R.tr R.elFam p (b true) = b false →
      R.tr R.elFam p (b false) = b true →
        j.comp p p = R.refl two ∧ p ≠ R.refl two ∧ j.comp p p ≠ p ∧
        ∀ q : R.Id two two, q = R.refl two ∨ q = p := fun p h1 h2 => by
    have hc : j.comp p p = R.refl two := ext _ _ (by rw [j.tr_comp, h1, h2, r])
      (by rw [j.tr_comp, h2, h1, r])
    have hp : p ≠ R.refl two := fun h => ne (by rw [h, r] at h1; exact h1)
    refine ⟨hc, hp, fun h => hp (h.symm.trans hc), fun q => ?_⟩
    have inj : R.tr R.elFam q (b true) ≠ R.tr R.elFam q (b false) := fun h =>
      ne ((e q).injective (by rw [he, he, h]))
    obtain ⟨c, hc⟩ := b.surjective (R.tr R.elFam q (b true))
    obtain ⟨d, hd⟩ := b.surjective (R.tr R.elFam q (b false))
    rw [← hc, ← hd] at inj
    cases c <;> cases d
    · exact (inj rfl).elim
    · exact .inr (ext _ _ (by rw [← hc, h1]) (by rw [← hd, h2]))
    · exact .inl (ext _ _ (by rw [← hc, r]) (by rw [← hd, r]))
    · exact (inj rfl).elim
  refine ⟨?_, all, ?_, e, he, fun p q => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Reading.step1 ua (Reading.swap b)
    have h1 : R.tr R.elFam p (b true) = b false := by rw [hp]; simp [Reading.swap]
    have h2 : R.tr R.elFam p (b false) = b true := by rw [hp]; simp [Reading.swap]
    exact ⟨p, ⟨h1, h2⟩, fun q hq => ext _ _ (hq.1.trans h1.symm) (hq.2.trans h2.symm)⟩
  · have : Finite (R.El two) := Finite.of_equiv Bool b
    rw [Nat.card_congr e]
    refine (Nat.card_perm (α := R.El two)).trans ?_
    rw [← Nat.card_congr b]
    simp
  · refine Equiv.ext fun a => ?_
    rw [he, j.tr_comp, Equiv.Perm.mul_apply, he, he]
  · refine Equiv.ext fun a => ?_
    rw [he, r]
    rfl

end Arche.Drills.Items.StrokesAndDigits
