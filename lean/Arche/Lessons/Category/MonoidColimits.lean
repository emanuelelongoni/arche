import Arche.Lessons.Category.Cocomplete

/-!
Congruences on monoids, coequalisers and coproducts of monoids (issue 516), and the coproduct of a family
of groups as a group. In Lean, `f ≫ g` is the prose `g ∘ f`. The smallest congruence is an intersection, and
words are lists with concatenation. Mathlib's generated congruences, free products and free monoids are
not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.MonoidColimits

open CategoryTheory Arche.Lessons.Category.Universal
open OneObjectMonoids (Mon MonoidMap)
open Coequalisers (HasCoequalisers)

universe u v w t s

/-! ### Congruences -/

/-- cat.cocomplete.monoids. An equivalence relation that respects products. -/
structure Congruence (M : Type u) [Monoid M] extends Setoid M where
  mul : ∀ {a a' b b' : M}, r a a' → r b b' → r (a * b) (a' * b')

section Quotients
variable {M : Type u} [Monoid M]

/-- The classes of a congruence. -/
def Classes (C : Congruence M) : Type u := Quotient C.toSetoid

/-- The class of an element. -/
def cls (C : Congruence M) (a : M) : Classes C := Quotient.mk C.toSetoid a

theorem cls_eq {C : Congruence M} {a b : M} : cls C a = cls C b ↔ C.r a b :=
  ⟨Quotient.exact, Quotient.sound (s := C.toSetoid)⟩

theorem cls_onto (C : Congruence M) (c : Classes C) : ∃ a, cls C a = c := Quotient.exists_rep c

/-- cat.cocomplete.monoids.proof step 1. The product of classes does not depend on representatives, and
the laws pass to the classes. -/
instance classMonoid (C : Congruence M) : Monoid (Classes C) where
  mul := Quotient.lift₂ (fun a b => cls C (a * b)) fun _ _ _ _ h h' => cls_eq.mpr (C.mul h h')
  one := cls C 1
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (cls C) (mul_assoc a b c)
  one_mul := by
    rintro ⟨a⟩
    exact congrArg (cls C) (one_mul a)
  mul_one := by
    rintro ⟨a⟩
    exact congrArg (cls C) (mul_one a)

/-- The projection is a homomorphism. -/
def quotientMap (C : Congruence M) : MonoidMap M (Classes C) := ⟨cls C, fun _ _ => rfl, rfl⟩

/-- cat.cocomplete.monoids.proof step 1. An intersection of congruences is a congruence. -/
def meet (F : Congruence M → Prop) : Congruence M where
  r a b := ∀ C, F C → C.r a b
  iseqv := ⟨fun a C _ => C.iseqv.refl a, fun h C hC => C.iseqv.symm (h C hC),
    fun h h' C hC => C.iseqv.trans (h C hC) (h' C hC)⟩
  mul h h' C hC := C.mul (h C hC) (h' C hC)

/-- The relation that holds between any two elements. -/
def total (M : Type u) [Monoid M] : Congruence M :=
  ⟨⟨fun _ _ => True, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, fun _ _ => trivial⟩

/-- The smallest congruence that contains `R`. -/
def smallest (R : M → M → Prop) : Congruence M := meet fun C => ∀ a b, R a b → C.r a b

theorem smallest_spec (R : M → M → Prop) :
    (∀ a b, R a b → (total M).r a b) ∧ (∀ a b, R a b → (smallest R).r a b) ∧
    ∀ C : Congruence M, (∀ a b, R a b → C.r a b) → ∀ a b, (smallest R).r a b → C.r a b :=
  ⟨fun _ _ _ => trivial, fun _ _ h _ hC => hC _ _ h, fun C hC _ _ h => h C hC⟩

/-- cat.cocomplete.monoids.proof step 2. The relation `k a = k b`. -/
def kernel {N : Type v} [Monoid N] (k : MonoidMap M N) : Congruence M where
  r a b := k.val a = k.val b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  mul {a a' b b'} h h' := by
    calc
      k.val (a * b) = k.val a * k.val b := k.product a b
      _ = k.val a' * k.val b' := by rw [h, h']
      _ = k.val (a' * b') := (k.product a' b').symm

/-- cat.cocomplete.monoids.proof step 2 (factor), clause 1. The test monoid lies in any universe. -/
theorem forcing (R : M → M → Prop) {N : Type v} [Monoid N] (k : MonoidMap M N) :
    ((∀ a b, R a b → k.val a = k.val b) ↔
      ∃ u : MonoidMap (Classes (smallest R)) N, u.after (quotientMap _) = k) ∧
    ∀ u u' : MonoidMap (Classes (smallest R)) N,
      u.after (quotientMap _) = u'.after (quotientMap _) → u = u' := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun u u' h => MonoidMap.ext fun c => ?_⟩
  · -- The decisive step. The kernel contains `R`, so it contains the smallest congruence.
    have inside (a b : M) : (smallest R).r a b → k.val a = k.val b :=
      (smallest_spec R).2.2 (kernel k) h a b
    refine ⟨⟨Quotient.lift k.val inside, ?_, k.unit⟩, MonoidMap.ext fun _ => rfl⟩
    rintro ⟨a⟩ ⟨b⟩
    exact k.product a b
  · rintro ⟨u, rfl⟩ a b h
    exact congrArg u.val (cls_eq.mpr ((smallest_spec R).2.1 a b h))
  · obtain ⟨a, rfl⟩ := cls_onto _ c
    exact congrFun (congrArg MonoidMap.val h) a

end Quotients

/-! ### Coequalisers -/

section Coequalise
variable {L : Type u} {M : Type v} [Monoid L] [Monoid M]

/-- The pairs `(f x, g x)`. -/
def Pairs (f g : MonoidMap L M) (a b : M) : Prop := ∃ x, f.val x = a ∧ g.val x = b

/-- cat.cocomplete.monoids.proof step 3 (coequaliser), clause 2, for monoids in any universes. -/
theorem coequalise (f g : MonoidMap L M) :
    (∀ x, (quotientMap (smallest (Pairs f g))).val (f.val x) =
      (quotientMap (smallest (Pairs f g))).val (g.val x)) ∧
    ∀ {N : Type w} [Monoid N] (k : MonoidMap M N), (∀ x, k.val (f.val x) = k.val (g.val x)) →
      ∃! u : MonoidMap (Classes (smallest (Pairs f g))) N, u.after (quotientMap _) = k := by
  refine ⟨fun x => cls_eq.mpr ((smallest_spec _).2.1 _ _ ⟨x, rfl, rfl⟩), fun k h => ?_⟩
  obtain ⟨u, hu⟩ := (forcing (Pairs f g) k).1.mp fun _ _ ⟨x, ha, hb⟩ => ha ▸ hb ▸ h x
  exact ⟨u, hu, fun u' hu' => (forcing _ k).2 u' u (hu'.trans hu.symm)⟩

theorem monCoequaliser {A B : Mon.{u}} (f g : A ⟶ B) :
    Coequaliser (C := Mon.{u}) (Q := Mon.mk (Classes (smallest (Pairs f g)))) f g
      (quotientMap (smallest (Pairs f g))) where
  fork := MonoidMap.ext (coequalise.{u, u, u} f g).1
  mediate _ k h := (coequalise f g).2 k fun x => congrFun (congrArg MonoidMap.val h) x

end Coequalise

/-! ### Words and coproducts -/

/-- Words in the letters from `A`. -/
def Words (A : Type u) : Type u := List A

/-- Concatenation, with the empty word. -/
instance (A : Type u) : Monoid (Words A) where
  mul x y := List.append x y
  one := []
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil

section Letters
variable {A : Type u} {N : Type v} [Monoid N]

/-- The word with one letter. -/
def letter (x : A) : Words A := [x]

/-- The product of the values of the letters. -/
def value (a : A → N) : List A → N
  | [] => 1
  | x :: w => a x * value a w

theorem value_append (a : A → N) (x y : List A) : value a (x ++ y) = value a x * value a y := by
  induction x with
  | nil => exact (one_mul _).symm
  | cons x w ih => exact (congrArg (a x * ·) ih).trans (mul_assoc _ _ _).symm

/-- cat.cocomplete.monoids.proof step 4 (words). A homomorphism out of words is given freely on the
letters. -/
theorem onLetters (a : A → N) : ∃! h : MonoidMap (Words A) N, ∀ x, h.val (letter x) = a x := by
  refine ⟨⟨value a, value_append a, rfl⟩, fun x => mul_one (a x), fun h hh => MonoidMap.ext fun w => ?_⟩
  -- Every word is a product of letters.
  induction w with
  | nil => exact h.unit
  | cons x w ih => exact (h.product (letter x) w).trans (congrArg₂ _ (hh x) ih)

end Letters

section Coproduct
variable {J : Type w} (M : J → Type v) [∀ j, Monoid (M j)]

/-- The pairs `((j,m)(j,n), (j,mn))` and `((j,1), ε)`. -/
inductive Relations : Words (Σ j, M j) → Words (Σ j, M j) → Prop
  | join (j : J) (m n : M j) : Relations (letter ⟨j, m⟩ * letter ⟨j, n⟩) (letter ⟨j, m * n⟩)
  | drop (j : J) : Relations (letter ⟨j, 1⟩) 1

/-- The coproduct: words modulo the relations. -/
abbrev Free : Type (max w v) := Classes (smallest (Relations M))

/-- cat.cocomplete.monoids.proof step 5 (injections). -/
def into (j : J) : MonoidMap (M j) (Free M) where
  val m := cls _ (letter ⟨j, m⟩)
  product m n := (cls_eq.mpr ((smallest_spec _).2.1 _ _ (.join j m n))).symm
  unit := cls_eq.mpr ((smallest_spec _).2.1 _ _ (.drop j))

/-- cat.cocomplete.monoids.proof step 6 (coproduct), clause 3, for monoids in any universes. -/
theorem copairing {N : Type s} [Monoid N] (a : ∀ j, MonoidMap (M j) N) :
    ∃! u : MonoidMap (Free M) N, ∀ j, u.after (into M j) = a j := by
  obtain ⟨h, hh, only⟩ := onLetters fun p : Σ j, M j => (a p.1).val p.2
  -- It respects the relations.
  have respects : ∀ x y, Relations M x y → h.val x = h.val y := by
    rintro _ _ (⟨j, m, n⟩ | ⟨j⟩)
    · calc
        h.val (letter ⟨j, m⟩ * letter ⟨j, n⟩) = h.val (letter ⟨j, m⟩) * h.val (letter ⟨j, n⟩) :=
          h.product _ _
        _ = (a j).val m * (a j).val n := by rw [hh, hh]
        _ = (a j).val (m * n) := ((a j).product m n).symm
        _ = h.val (letter ⟨j, m * n⟩) := (hh ⟨j, m * n⟩).symm
    · exact (hh ⟨j, 1⟩).trans ((a j).unit.trans h.unit.symm)
  obtain ⟨u, hu⟩ := (forcing (Relations M) h).1.mp respects
  have onWords (w : Words (Σ j, M j)) : u.val (cls _ w) = h.val w :=
    congrFun (congrArg MonoidMap.val hu) w
  refine ⟨u, fun j => MonoidMap.ext fun m => (onWords _).trans (hh ⟨j, m⟩), fun u' hu' => ?_⟩
  refine (forcing (Relations M) h).2 u' u ?_
  have same : u'.after (quotientMap _) = h := only _ fun ⟨j, m⟩ =>
    congrFun (congrArg MonoidMap.val (hu' j)) m
  exact same.trans hu.symm

theorem monCoproduct {J : Type u} (M : J → Mon.{u}) :
    FamilyCoproduct (C := Mon.{u}) (P := Mon.mk (Free fun j => (M j).carrier)) (X := M)
      (fun j => into (fun j => (M j).carrier) j) :=
  fun _ a => copairing (fun j => (M j).carrier) a

/-- Every class is a product of letters, so a property of letters that products keep holds for all. -/
theorem wordsInduction {p : Free M → Prop} (one : p 1) (mul : ∀ x y, p x → p y → p (x * y))
    (letters : ∀ j m, p ((into M j).val m)) (x : Free M) : p x := by
  obtain ⟨w, rfl⟩ := cls_onto _ x
  induction w with
  | nil => exact one
  | cons a w ih => exact mul ((into M a.1).val a.2) (cls _ w) (letters a.1 a.2) ih

end Coproduct

/-! ### Groups -/

section Groups
variable {J : Type w} (G : J → Type v) [∀ j, Group (G j)]

/-- cat.cocomplete.standard.proof step 1 (groups). If all the monoids are groups, every class has an
inverse. -/
theorem invertible (x : Free G) : IsUnit x := by
  refine wordsInduction G isUnit_one (fun _ _ => IsUnit.mul) (fun j m => ?_) x
  refine ⟨⟨(into G j).val m, (into G j).val m⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← (into G j).product, mul_inv_cancel, (into G j).unit]
  · rw [← (into G j).product, inv_mul_cancel, (into G j).unit]

/-- The coproduct of groups as a group, with the product of the monoid. -/
noncomputable instance freeGroup : Group (Free G) := groupOfIsUnit (invertible G)

/-- A map of `MonoidMap` as a homomorphism of Mathlib, and back. -/
def asHom {A : Type u} {B : Type v} [Monoid A] [Monoid B] (f : MonoidMap A B) : A →* B :=
  ⟨⟨f.val, f.unit⟩, f.product⟩

def ofHom {A : Type u} {B : Type v} [Monoid A] [Monoid B] (f : A →* B) : MonoidMap A B :=
  ⟨f, map_mul f, map_one f⟩

theorem groupCopairing {K : Type s} [Group K] (a : ∀ j, G j →* K) :
    ∃! u : Free G →* K, ∀ j, u.comp (asHom (into G j)) = a j := by
  obtain ⟨u, hu, only⟩ := copairing G fun j => ofHom (a j)
  refine ⟨asHom u, fun j => MonoidHom.ext fun x => congrFun (congrArg MonoidMap.val (hu j)) x,
    fun u' hu' => MonoidHom.ext fun x => ?_⟩
  have same := only (ofHom u') fun j => MonoidMap.ext fun x => DFunLike.congr_fun (hu' j) x
  exact congrFun (congrArg MonoidMap.val same) x

/-- cat.cocomplete.rings, the remark on groups. Every group embeds in the coproduct. -/
theorem groupsEmbed {J : Type w} (G : J → Type v) [∀ j, Group (G j)] (j : J) :
    Function.Injective (into G j).val := by
  classical
  -- The identity on `G j`, and the trivial homomorphism on every other group.
  obtain ⟨u, hu, _⟩ := groupCopairing G (K := G j) fun k =>
    if h : k = j then h ▸ MonoidHom.id (G k) else 1
  have left (x : G j) : u ((into G j).val x) = x := by
    have value := DFunLike.congr_fun (hu j) x
    rw [dite_eq_left rfl] at value
    exact value
  exact Function.LeftInverse.injective left

end Groups

/-- cat.cocomplete.standard.proof step 1 (groups). The coproduct of groups. -/
theorem grpCoproduct {J : Type u} (G : J → GrpCat.{u}) :
    FamilyCoproduct (P := GrpCat.of (Free fun j => G j)) (X := G)
      (fun j => GrpCat.ofHom (asHom (into (fun j => G j) j))) := by
  intro S a
  obtain ⟨u, hu, only⟩ := groupCopairing (fun j => G j) fun j => (a j).hom
  exact ⟨GrpCat.ofHom u, fun j => GrpCat.hom_ext (hu j), fun u' hu' =>
    GrpCat.hom_ext (only u'.hom fun j => congrArg GrpCat.Hom.hom (hu' j))⟩

/-! ### The example -/

section Example
open Multiplicative

/-- Multiplication by `m` on the natural numbers with addition. -/
def times (m : ℕ) : MonoidMap (Multiplicative ℕ) (Multiplicative ℕ) where
  val n := ofAdd (m * n.toAdd)
  product x y := congrArg ofAdd (Nat.mul_add m x.toAdd y.toAdd)
  unit := rfl

/-- Equal, or both at least 2 with a difference divisible by 3. -/
def Near (a b : ℕ) : Prop := a = b ∨ 2 ≤ a ∧ 2 ≤ b ∧ a % 3 = b % 3

def near : Congruence (Multiplicative ℕ) where
  r a b := Near a.toAdd b.toAdd
  iseqv := by
    refine ⟨fun _ => .inl rfl, fun h => ?_, fun h h' => ?_⟩ <;> unfold Near at * <;> omega
  mul {a a' b b'} h h' := by
    change Near (a.toAdd + b.toAdd) (a'.toAdd + b'.toAdd)
    unfold Near at *
    omega

/-- The relation `≈` of the example. -/
def five : Congruence (Multiplicative ℕ) := smallest (Pairs (times 2) (times 5))

theorem five_iff (a b : ℕ) : five.r (ofAdd a) (ofAdd b) ↔ Near a b := by
  have contains : ∀ x y, Pairs (times 2) (times 5) x y → five.r x y := (smallest_spec _).2.1
  constructor
  · refine (smallest_spec _).2.2 near ?_ _ _
    rintro _ _ ⟨n, rfl, rfl⟩
    change Near (2 * n.toAdd) (5 * n.toAdd)
    unfold Near
    omega
  · -- `2 ≈ 5` gives `2 + k ≈ 5 + k`.
    have start : five.r (ofAdd 2) (ofAdd 5) := contains _ _ ⟨ofAdd 1, rfl, rfl⟩
    have shift (k : ℕ) : five.r (ofAdd (2 + k)) (ofAdd (5 + k)) := five.mul start (five.iseqv.refl (ofAdd k))
    have many (k n : ℕ) : five.r (ofAdd (2 + k)) (ofAdd (2 + k + 3 * n)) := by
      induction n with
      | zero => exact five.iseqv.refl _
      | succ n ih =>
        refine five.iseqv.trans ih ?_
        have step := shift (k + 3 * n)
        rwa [show 2 + (k + 3 * n) = 2 + k + 3 * n by omega,
          show 5 + (k + 3 * n) = 2 + k + 3 * (n + 1) by omega] at step
    have up {a b : ℕ} (ha : 2 ≤ a) (le : a ≤ b) (same : a % 3 = b % 3) :
        five.r (ofAdd a) (ofAdd b) := by
      have step := many (a - 2) ((b - a) / 3)
      rwa [show 2 + (a - 2) = a by omega, show a + 3 * ((b - a) / 3) = b by omega] at step
    rintro (rfl | ⟨ha, hb, same⟩)
    · exact five.iseqv.refl _
    · rcases le_total a b with h | h
      · exact up ha h same
      · exact five.iseqv.symm (up hb h same.symm)

/-- cat.cocomplete.monoids, the example. Every number is in exactly one of the classes of 0, 1, 2, 3 and
4, and the class of 1 has no inverse. -/
theorem fiveClasses :
    (∀ k, five.r (ofAdd (2 + k)) (ofAdd (5 + k))) ∧
    (∀ a b : ℕ, five.r (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
        a = b ∨ 2 ≤ a ∧ 2 ≤ b ∧ a % 3 = b % 3) ∧
    (∀ a, (five.r (ofAdd 0) (ofAdd a) ↔ a = 0) ∧ (five.r (ofAdd 1) (ofAdd a) ↔ a = 1) ∧
      (five.r (ofAdd 2) (ofAdd a) ↔ ∃ n, a = 2 + 3 * n) ∧
      (five.r (ofAdd 3) (ofAdd a) ↔ ∃ n, a = 3 + 3 * n) ∧
      (five.r (ofAdd 4) (ofAdd a) ↔ ∃ n, a = 4 + 3 * n)) ∧
    Nat.card (Classes five) = 5 ∧ ∀ c : Classes five, cls five (ofAdd 1) * c ≠ 1 := by
  refine ⟨fun k => (five_iff _ _).mpr (.inr ⟨by omega, by omega, by omega⟩), five_iff, fun a => ?_, ?_, ?_⟩
  · simp only [five_iff, Near]
    refine ⟨by omega, by omega, ⟨fun h => ⟨(a - 2) / 3, by omega⟩, ?_⟩,
      ⟨fun h => ⟨(a - 3) / 3, by omega⟩, ?_⟩, ⟨fun h => ⟨(a - 4) / 3, by omega⟩, ?_⟩⟩ <;>
    · rintro ⟨n, rfl⟩
      omega
  · have bijective : Function.Bijective fun i : Fin 5 => cls five (ofAdd i.val) := by
      constructor
      · intro i j h
        have := (five_iff _ _).mp (cls_eq.mp h)
        unfold Near at this
        exact Fin.ext (by omega)
      · intro c
        obtain ⟨a, rfl⟩ := cls_onto _ c
        by_cases small : a.toAdd < 2
        · exact ⟨⟨a.toAdd, by omega⟩, rfl⟩
        · refine ⟨⟨2 + (a.toAdd - 2) % 3, by omega⟩, cls_eq.mpr ((five_iff _ a.toAdd).mpr (.inr ?_))⟩
          refine ⟨by simp, by omega, ?_⟩
          change (2 + (a.toAdd - 2) % 3) % 3 = a.toAdd % 3
          omega
    rw [← Nat.card_congr (Equiv.ofBijective _ bijective), Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro c h
    obtain ⟨b, rfl⟩ := cls_onto _ c
    have := (five_iff (1 + b.toAdd) 0).mp (cls_eq.mp h)
    unfold Near at this
    omega

end Example

/-- cat.cocomplete.monoids.proof, clauses 1 to 3 and the example. -/
theorem monoids :
    (∀ {M : Type u} [Monoid M] (R : M → M → Prop),
      (∀ a b, R a b → (smallest R).r a b) ∧
      (∀ C : Congruence M, (∀ a b, R a b → C.r a b) → ∀ a b, (smallest R).r a b → C.r a b) ∧
      ∀ {N : Type v} [Monoid N] (k : MonoidMap M N),
        ((∀ a b, R a b → k.val a = k.val b) ↔
          ∃ u : MonoidMap (Classes (smallest R)) N, u.after (quotientMap _) = k) ∧
        ∀ u u' : MonoidMap (Classes (smallest R)) N,
          u.after (quotientMap _) = u'.after (quotientMap _) → u = u') ∧
    ((∀ {L : Type u} {M : Type v} [Monoid L] [Monoid M] (f g : MonoidMap L M),
        (∀ x, (quotientMap (smallest (Pairs f g))).val (f.val x) =
          (quotientMap (smallest (Pairs f g))).val (g.val x)) ∧
        ∀ {N : Type w} [Monoid N] (k : MonoidMap M N), (∀ x, k.val (f.val x) = k.val (g.val x)) →
          ∃! u : MonoidMap (Classes (smallest (Pairs f g))) N, u.after (quotientMap _) = k) ∧
      ∀ {A B : Mon.{u}} (f g : A ⟶ B),
        Coequaliser (C := Mon.{u}) (Q := Mon.mk (Classes (smallest (Pairs f g)))) f g
          (quotientMap (smallest (Pairs f g)))) ∧
    ((∀ {J : Type w} (M : J → Type v) [∀ j, Monoid (M j)] {N : Type s} [Monoid N]
        (a : ∀ j, MonoidMap (M j) N),
        ∃! u : MonoidMap (Free M) N, ∀ j, u.after (into M j) = a j) ∧
      ∀ {J : Type u} (M : J → Mon.{u}),
        FamilyCoproduct (C := Mon.{u}) (P := Mon.mk (Free fun j => (M j).carrier)) (X := M)
          (fun j => into (fun j => (M j).carrier) j)) ∧
    ((∀ a b : ℕ, five.r (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
        a = b ∨ 2 ≤ a ∧ 2 ≤ b ∧ a % 3 = b % 3) ∧
      Nat.card (Classes five) = 5 ∧ ∀ c : Classes five, cls five (Multiplicative.ofAdd 1) * c ≠ 1) :=
  ⟨fun R => ⟨(smallest_spec R).2.1, (smallest_spec R).2.2, fun k => forcing R k⟩,
    ⟨fun f g => coequalise f g, monCoequaliser⟩, ⟨fun M _ => copairing M, monCoproduct⟩,
    fiveClasses.2.1, fiveClasses.2.2.2⟩

end Arche.Lessons.Category.MonoidColimits
