import Arche.Lessons.First.W2Structures.IrreducibleGroups
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhatOneMayForget
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass
open Arche.Lessons.First.W2Structures.IrreducibleGroups

/-!
Certificates for the drills of
`library/drills/dev.alg.structures.quotient.what-one-may-forget.yaml`.

For a single operation, "related inputs give related results" is written out as `Respects₁` and
`Respects₂`. Where there are several operations, algebras and congruences (`Cong`) are those of
`alg.universal.variety`: `abAlg` has `0`, `-`, `+`; `ringAlg` has `0`, `1`, `-`, `+`, `·`; `latAlg` has
the greatest lower and the least upper bound, which are the smaller and the larger element in a chain.
-/

universe u

/-- Related inputs give related results, for an operation with one place. -/
def Respects₁ {X : Type u} (r : X → X → Prop) (op : X → X) : Prop :=
  ∀ a a', r a a' → r (op a) (op a')

/-- Related inputs give related results, for an operation with two places. -/
def Respects₂ {X : Type u} (r : X → X → Prop) (op : X → X → X) : Prop :=
  ∀ a a' b b', r a a' → r b b' → r (op a b) (op a' b')

/-- `x` and `y` agree in the feature `f`. -/
def Agree {X Y : Type u} (f : X → Y) (x y : X) : Prop := f x = f y

/-! ### What may one forget? -/

/-- The last decimal digit. (`Nat.digits` lists the digits from the last to the first, and the list for
`0` is empty.) -/
def lastDigit (n : ℕ) : ℕ := (Nat.digits 10 n).headD 0

/-- The first decimal digit. -/
def firstDigit (n : ℕ) : ℕ := (Nat.digits 10 n).getLastD 0

/-- The number of decimal digits; `0` has one digit. -/
def digitCount (n : ℕ) : ℕ := max 1 (Nat.digits 10 n).length

lemma lastDigit_eq (n : ℕ) : lastDigit n = n % 10 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [lastDigit]
  · simp [lastDigit, Nat.digits_def' (by norm_num : 1 < 10) h]

/-- Drill `dev.alg.structures.quotient.what-one-may-forget/forget-and-add`. For `+` on `0, 1, 2, …` the
same last digit (option 0), the same remainder modulo `7` (option 2) and "both are `0`, or neither is"
(option 4) are congruences; the same first digit (option 1) and the same number of digits (option 3)
are not. The last digit and the remainder of a sum are found from those of the two numbers, and
`x + y = 0` exactly if both are `0`. The counterexamples are `5 + 5 = 10` with `5 + 50 = 55`, and
`1 + 1 = 2` with `5 + 5 = 10`. -/
theorem forget_and_add :
    (Respects₂ (Agree lastDigit) (· + ·) ∧
      ¬ Respects₂ (Agree firstDigit) (· + ·) ∧
      Respects₂ (Agree (· % 7)) (· + ·) ∧
      ¬ Respects₂ (Agree digitCount) (· + ·) ∧
      Respects₂ (fun x y : ℕ => (x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ y ≠ 0)) (· + ·)) ∧
    ((∀ x y, lastDigit (x + y) = lastDigit (lastDigit x + lastDigit y)) ∧
      (∀ x y : ℕ, (x + y) % 7 = (x % 7 + y % 7) % 7) ∧
      ∀ x y : ℕ, x + y = 0 ↔ x = 0 ∧ y = 0) ∧
    (firstDigit 5 = firstDigit 50 ∧ firstDigit (5 + 5) = 1 ∧ firstDigit (5 + 50) = 5) ∧
    (digitCount 1 = digitCount 5 ∧ digitCount (1 + 1) = 1 ∧ digitCount (5 + 5) = 2) := by
  have hl : ∀ x y, lastDigit (x + y) = lastDigit (lastDigit x + lastDigit y) := by
    intro x y; simp only [lastDigit_eq]; omega
  have hf : firstDigit 5 = firstDigit 50 ∧ firstDigit (5 + 5) = 1 ∧ firstDigit (5 + 50) = 5 := by
    norm_num [firstDigit]
  have hc : digitCount 1 = digitCount 5 ∧ digitCount (1 + 1) = 1 ∧ digitCount (5 + 5) = 2 := by
    norm_num [digitCount]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨hl, fun x y => Nat.add_mod x y 7, fun x y => by omega⟩, hf, hc⟩
  · intro a a' b b' (h : lastDigit a = lastDigit a') (k : lastDigit b = lastDigit b')
    change lastDigit (a + b) = lastDigit (a' + b')
    rw [hl, h, k, ← hl]
  · intro h
    have e : firstDigit (5 + 5) = firstDigit (5 + 50) := h 5 5 5 50 rfl hf.1
    rw [hf.2.1, hf.2.2] at e
    omega
  · intro a a' b b' (h : a % 7 = a' % 7) (k : b % 7 = b' % 7)
    change (a + b) % 7 = (a' + b') % 7
    omega
  · intro h
    have e : digitCount (1 + 1) = digitCount (5 + 5) := h 1 5 1 5 hc.1 hc.1
    rw [hc.2.1, hc.2.2] at e
    omega
  · intro a a' b b' h k
    change (a + b = 0 ∧ a' + b' = 0) ∨ (a + b ≠ 0 ∧ a' + b' ≠ 0)
    omega

/-- Both are positive, or both are negative, or both are `0`. -/
def SameSign (x y : ℝ) : Prop := (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) ∨ (x = 0 ∧ y = 0)

lemma sameSign_iff (x y : ℝ) : SameSign x y ↔ SignType.sign x = SignType.sign y := by
  unfold SameSign
  rcases lt_trichotomy x 0 with h | h | h <;> rcases lt_trichotomy y 0 with k | k | k <;>
    first
    | (refine iff_of_false ?_ ?_
       · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> linarith
       · simp only [h, k, sign_neg, sign_pos, sign_zero]; decide)
    | (refine iff_of_true ?_ ?_
       · first | exact Or.inl ⟨h, k⟩ | exact Or.inr (Or.inl ⟨h, k⟩) | exact Or.inr (Or.inr ⟨h, k⟩)
       · simp only [h, k, sign_neg, sign_pos])

/-- Drill `dev.alg.structures.quotient.what-one-may-forget/sign-of-a-result`. The product (option 1),
the change of sign (option 2) and the larger of two numbers (option 4) give related results for related
inputs; the sum (option 0) and the difference (option 3) do not. The sign of a product is the product
of the signs, the sign of `-x` is the opposite one, and the sign of the larger number is the larger of
the signs in the order negative, zero, positive. The counterexamples are `2 + (-1)` with `1 + (-2)`,
and `2 - 1` with `1 - 2`. -/
theorem sign_of_a_result :
    Equivalence SameSign ∧
    (¬ Respects₂ SameSign (· + ·) ∧
      Respects₂ SameSign (· * ·) ∧
      Respects₁ SameSign (- ·) ∧
      ¬ Respects₂ SameSign (· - ·) ∧
      Respects₂ SameSign max) ∧
    ((∀ x y : ℝ, SignType.sign (x * y) = SignType.sign x * SignType.sign y) ∧
      (∀ x : ℝ, SignType.sign (-x) = -SignType.sign x) ∧
      (∀ x y : ℝ, SignType.sign (max x y) = max (SignType.sign x) (SignType.sign y)) ∧
      (-1 : SignType) < 0 ∧ (0 : SignType) < 1) ∧
    ((SameSign 2 1 ∧ SameSign (-1) (-2) ∧ (0 : ℝ) < 2 + (-1) ∧ (1 : ℝ) + (-2) < 0) ∧
      SameSign 1 2 ∧ (0 : ℝ) < 2 - 1 ∧ (1 : ℝ) - 2 < 0) := by
  have hm : ∀ x y : ℝ, SignType.sign (x * y) = SignType.sign x * SignType.sign y := sign_mul
  have hn : ∀ x : ℝ, SignType.sign (-x) = -SignType.sign x := Left.sign_neg
  have hx : ∀ x y : ℝ, SignType.sign (max x y) = max (SignType.sign x) (SignType.sign y) :=
    fun _ _ => SignType.sign.monotone.map_max
  have h1 : SameSign 2 1 ∧ SameSign (-1) (-2) ∧ (0 : ℝ) < 2 + (-1) ∧ (1 : ℝ) + (-2) < 0 := by
    norm_num [SameSign]
  have h2 : SameSign 1 2 ∧ (0 : ℝ) < 2 - 1 ∧ (1 : ℝ) - 2 < 0 := by norm_num [SameSign]
  refine ⟨⟨fun x => (sameSign_iff x x).mpr rfl, fun {x y} h => ?_, fun {x y z} h k => ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨hm, hn, hx, by decide, by decide⟩, h1, h2⟩
  · rw [sameSign_iff] at h ⊢; exact h.symm
  · rw [sameSign_iff] at h k ⊢; exact h.trans k
  · intro h
    have e : SameSign (2 + (-1)) (1 + (-2)) := h _ _ _ _ h1.1 h1.2.1
    norm_num [SameSign] at e
  · intro a a' b b' h k
    rw [sameSign_iff] at h k ⊢
    rw [hm, hm, h, k]
  · intro a a' h
    rw [sameSign_iff] at h ⊢
    rw [hn, hn, h]
  · intro h
    have e : SameSign (2 - 1) (1 - 2) := h _ _ _ _ h1.1 h2.1
    norm_num [SameSign] at e
  · intro a a' b b' h k
    rw [sameSign_iff] at h k ⊢
    rw [hx, hx, h, k]

/-! ### Each place is tested -/

/-- The remainder of `2y` modulo `3`, as an operation on `{0, 1, 2}` that forgets `x`. -/
def twice (_x y : Fin 3) : Fin 3 := 2 * y

/-- The relation on `{0, 1, 2}` in which `0 ∼ 1` and `2` is alone. -/
def zeroOne : Setoid (Fin 3) := Setoid.ker (![0, 0, 1] : Fin 3 → Fin 2)

/-- Drill `dev.alg.structures.quotient.what-one-may-forget/only-the-first-place`. The answer is no: it
does not follow for all operations and equivalence relations. On `{0, 1, 2}` with `x * y` the remainder
of `2y` modulo `3`, and `0 ∼ 1` with `2` alone, the test in the first place is passed, but `0 * 0 = 0`
and `0 * 1 = 2` are not related. If `x * y = y * x` for all `x` and `y`, then the test in the first
place is enough, on every set. -/
theorem only_the_first_place :
    (¬ ∀ (X : Type) (op : X → X → X) (r : Setoid X),
      (∀ a a' c, r a a' → r (op a c) (op a' c)) → Respects₂ r op) ∧
    ((∀ x y : Fin 3, (twice x y).val = (2 * y.val) % 3) ∧
      (∀ x y : Fin 3, zeroOne x y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) ∧
      (∀ a a' c, zeroOne a a' → zeroOne (twice a c) (twice a' c)) ∧
      zeroOne 0 1 ∧ twice 0 0 = 0 ∧ twice 0 1 = 2 ∧ ¬ zeroOne 0 2) ∧
    ∀ (X : Type u) (op : X → X → X) (r : Setoid X), (∀ x y, op x y = op y x) →
      (∀ a a' c, r a a' → r (op a c) (op a' c)) → Respects₂ r op := by
  have test : ∀ a a' c, zeroOne a a' → zeroOne (twice a c) (twice a' c) :=
    fun _ _ c _ => zeroOne.refl (twice 0 c)
  have h01 : zeroOne 0 1 := rfl
  have h02 : ¬ zeroOne 0 2 := fun h => absurd (show (0 : Fin 2) = 1 from h) (by decide)
  refine ⟨fun h => h02 (h _ twice zeroOne test 0 0 0 1 (zeroOne.refl 0) h01),
    ⟨by decide, ?_, test, h01, rfl, rfl, h02⟩, ?_⟩
  · intro x y
    change (![0, 0, 1] : Fin 3 → Fin 2) x = ![0, 0, 1] y ↔ _
    revert x y
    decide
  · intro X op r comm h a a' b b' ha hb
    have h2 := h b b' a' hb
    rw [comm b, comm b'] at h2
    exact r.trans (h a a' b ha) h2

/-- Both hours are among `0, …, 5`, or both are among `6, …, 11`. -/
def halfDay (a b : ZMod 12) : Prop :=
  (a ∈ ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)) ∧ b ∈ ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))) ∨
  (a ∈ ({6, 7, 8, 9, 10, 11} : Finset (ZMod 12)) ∧ b ∈ ({6, 7, 8, 9, 10, 11} : Finset (ZMod 12)))

instance : DecidableRel halfDay := fun a b => by unfold halfDay; infer_instance

/-- Drill `dev.alg.structures.quotient.what-one-may-forget/broken-line`. The first line is right: the
relation is an equivalence relation, and its classes are two sets with six hours. The second line only
names the hours. The third line, which is the keyed one, is false: for `a = 1`, `a' = 4`, `b = 4` the
sums are `5` and `8`. The fourth would follow from the third. What was to be proved is false too. -/
theorem broken_line :
    (Equivalence halfDay ∧
      (∀ a, {b | halfDay a b} = ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)) ∨
        {b | halfDay a b} = ({6, 7, 8, 9, 10, 11} : Finset (ZMod 12))) ∧
      {b | halfDay 0 b} = ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)) ∧
      {b | halfDay 6 b} = ({6, 7, 8, 9, 10, 11} : Finset (ZMod 12)) ∧
      ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)).card = 6 ∧
      ({6, 7, 8, 9, 10, 11} : Finset (ZMod 12)).card = 6) ∧
    (¬ ∀ a a' b b', halfDay a a' → halfDay b b' →
      halfDay (a + b) (a' + b) ∧ halfDay (a' + b) (a' + b')) ∧
    (halfDay 1 4 ∧ (1 + 4 : ZMod 12) = 5 ∧ (4 + 4 : ZMod 12) = 8 ∧ ¬ halfDay 5 8) ∧
    (∀ a a' b b', halfDay (a + b) (a' + b) ∧ halfDay (a' + b) (a' + b') →
      halfDay (a + b) (a' + b')) ∧
    ¬ Respects₂ halfDay (· + ·) := by
  have hr : ∀ a, halfDay a a := by decide
  have hs : ∀ a b, halfDay a b → halfDay b a := by decide
  have ht : ∀ a b c, halfDay a b → halfDay b c → halfDay a c := by decide
  have hw : halfDay 1 4 ∧ (1 + 4 : ZMod 12) = 5 ∧ (4 + 4 : ZMod 12) = 8 ∧ ¬ halfDay 5 8 := by decide
  have h0 : {b | halfDay 0 b} = ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)) := by
    ext b; revert b; change ∀ b, halfDay 0 b ↔ b ∈ ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)); decide
  have h6 : {b | halfDay 6 b} = ({6, 7, 8, 9, 10, 11} : Finset (ZMod 12)) := by
    ext b; revert b; change ∀ b, halfDay 6 b ↔ b ∈ ({6, 7, 8, 9, 10, 11} : Finset (ZMod 12)); decide
  have hc : ∀ a, halfDay 0 a ∨ halfDay 6 a := by decide
  have same : ∀ a b, halfDay a b → {x | halfDay b x} = {x | halfDay a x} := fun a b h =>
    Set.ext fun x => ⟨ht a b x h, ht b a x (hs a b h)⟩
  refine ⟨⟨⟨hr, hs _ _, ht _ _ _⟩, fun a => ?_, h0, h6, by decide, by decide⟩, fun h => ?_, hw,
    fun a a' b b' h => ht _ _ _ h.1 h.2, fun h => ?_⟩
  · rcases hc a with h | h
    · exact Or.inl ((same _ _ h).trans h0)
    · exact Or.inr ((same _ _ h).trans h6)
  · exact hw.2.2.2 (h 1 4 4 4 hw.1 (hr 4)).1
  · exact hw.2.2.2 (h 1 4 4 4 hw.1 (hr 4))

/-! ### How many congruences? -/

/-- The sets with the property `p` are as many as the finite sets in the list `l`. -/
lemma sets_eq {X : Type} [Fintype X] [DecidableEq X] {p : Set X → Prop} {l : Finset (Finset X)}
    (h : ∀ s : Finset X, p s ↔ s ∈ l) :
    {I | p I} = (fun s : Finset X => (s : Set X)) '' l ∧ {I | p I}.ncard = l.card := by
  have e : {I | p I} = (fun s : Finset X => (s : Set X)) '' l := by
    ext I
    constructor
    · intro hI
      have hI' : p (I.toFinite.toFinset : Set X) := by simpa using hI
      exact ⟨I.toFinite.toFinset, (h _).mp hI', by simp⟩
    · rintro ⟨s, hs, rfl⟩
      exact (h s).mpr hs
  exact ⟨e, by rw [e, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]⟩

/-- A congruence of an abelian group is known from the class of `0`. -/
lemma ab_known {G : Type u} [AddCommGroup G] (α β : Cong (abAlg G))
    (h : {x : G | α.rel x (0 : G)} = {x : G | β.rel x (0 : G)}) : α = β :=
  congSubgroup.injective (SetLike.coe_injective h)

/-- The class of `0` can be every subgroup, and nothing else. -/
lemma ab_occurs {G : Type u} [AddCommGroup G] (I : Set G) :
    (∃ α : Cong (abAlg G), {x : G | α.rel x (0 : G)} = I) ↔ ∃ H : AddSubgroup G, (H : Set G) = I := by
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨congSubgroup α, rfl⟩
  · rintro ⟨H, rfl⟩
    exact ⟨congSubgroup.symm H, congrArg (fun K : AddSubgroup G => (K : Set G))
      (congSubgroup.apply_symm_apply H)⟩

/-- A congruence of a ring is known from the class of `0`. -/
lemma ring_known {R : Type u} [Ring R] (α β : Cong (ringAlg R))
    (h : {x : R | α.rel x (0 : R)} = {x : R | β.rel x (0 : R)}) : α = β := by
  have add (γ : Cong (ringAlg R)) {a a' b b' : R} (h : γ.rel a a') (k : γ.rel b b') :
      γ.rel (a + b : R) (a' + b' : R) :=
    γ.respects RingSym.add ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)
  have key (γ : Cong (ringAlg R)) (a b : R) : γ.rel a b ↔ γ.rel (a - b : R) (0 : R) := by
    constructor
    · intro h
      have := add γ h (γ.equiv.refl (-b : R))
      rwa [← sub_eq_add_neg, add_neg_cancel] at this
    · intro h
      have := add γ h (γ.equiv.refl b)
      rwa [sub_add_cancel, zero_add] at this
  exact cong_ext fun (a b : R) =>
    (key α a b).trans ((Set.ext_iff.mp h (a - b : R)).trans (key β a b).symm)

/-- If congruences are known from the class of an element, they are as many as these classes. -/
lemma card_eq {C : Type u} {X : Type u} (f : C → Set X) (hf : ∀ α β, f α = f β → α = β) :
    Nat.card C = {I | ∃ α, f α = I}.ncard := by
  change _ = (Set.range f).ncard
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]

/-- The pairs of remainders modulo `2`, added and multiplied entry by entry. -/
abbrev Pairs : Type := ZMod 2 × ZMod 2

lemma pairs_subgroups (s : Finset Pairs) : (∃ H : AddSubgroup Pairs, (H : Set Pairs) = s) ↔
    s ∈ ({{(0, 0)}, Finset.univ, {(0, 0), (1, 0)}, {(0, 0), (0, 1)}, {(0, 0), (1, 1)}} :
      Finset (Finset Pairs)) := by
  have e : (∃ H : AddSubgroup Pairs, (H : Set Pairs) = s) ↔
      (0 ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) ∧ ∀ x ∈ s, -x ∈ s) := by
    constructor
    · rintro ⟨H, h⟩
      have m : ∀ x, x ∈ s ↔ x ∈ H := fun x => by rw [← Finset.mem_coe, ← h]; rfl
      simp only [m]
      exact ⟨H.zero_mem, fun _ hx _ hy => H.add_mem hx hy, fun _ hx => H.neg_mem hx⟩
    · rintro ⟨h0, ha, hn⟩
      exact ⟨{ carrier := s, zero_mem' := h0, add_mem' := fun {x y} hx hy => ha x hx y hy,
               neg_mem' := fun {x} hx => hn x hx }, rfl⟩
  rw [e]
  clear e
  revert s
  decide

set_option synthInstance.maxSize 2000 in
lemma pairs_ideals (s : Finset Pairs) : IsIdeal (s : Set Pairs) ↔
    s ∈ ({{(0, 0)}, Finset.univ, {(0, 0), (1, 0)}, {(0, 0), (0, 1)}} : Finset (Finset Pairs)) := by
  have e : IsIdeal (s : Set Pairs) ↔ (0 ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) ∧ (∀ x ∈ s, -x ∈ s) ∧
      ∀ x ∈ s, ∀ r, r * x ∈ s) :=
    ⟨fun h => ⟨h.zero, h.add, h.neg, fun x hx r => h.left r x hx⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, fun r x hx => h.2.2.2 x hx r,
        fun r x hx => mul_comm r x ▸ h.2.2.2 x hx r⟩⟩
  rw [e]
  clear e
  revert s
  decide

/-- An ideal of the rational numbers that contains some `x ≠ 0` contains `1` and everything. -/
lemma rat_ideal {I : Set ℚ} (hI : IsIdeal I) {x : ℚ} (hx : x ∈ I) (h : x ≠ 0) :
    1 / x * x = 1 ∧ 1 ∈ I ∧ I = Set.univ := by
  have e : 1 / x * x = 1 := one_div_mul_cancel h
  have h1 : (1 : ℚ) ∈ I := e ▸ hI.left (1 / x) x hx
  exact ⟨e, h1, Set.eq_univ_of_forall fun r => mul_one r ▸ hI.left r 1 h1⟩

lemma rat_ideals : {I : Set ℚ | IsIdeal I} = {{0}, Set.univ} := by
  ext I
  constructor
  · intro (hI : IsIdeal I)
    by_cases h : ∃ x ∈ I, x ≠ 0
    · obtain ⟨x, hx, h⟩ := h
      exact Or.inr (rat_ideal hI hx h).2.2
    · push Not at h
      exact Or.inl (Set.Subset.antisymm h (Set.singleton_subset_iff.mpr hI.zero))
  · rintro (rfl | rfl)
    · constructor <;> simp
    · constructor <;> simp

/-- Drill `dev.alg.structures.quotient.what-one-may-forget/group-or-ring`. The pairs of remainders
modulo `2` have `5` congruences for `+`, `-`, `(0,0)`, and `4` as a ring; the rational numbers have `2`
as a ring. In every algebra equality is a congruence, and so is the relation in which all elements are
related. For every abelian group and for every ring a congruence is known from the class of `0`; the
classes that occur are all subgroups, and all two-sided ideals. For the pairs these are the five and the
four sets of the explanation; `{(0,0), (1,1)}` is no ideal, because it contains `(1,1)` and not
`(1,0) · (1,1)`. An ideal of the rational numbers that contains some `x ≠ 0` contains `(1/x) · x = 1`,
and so everything. -/
theorem group_or_ring :
    (Nat.card (Cong (abAlg Pairs)) = 5 ∧ Nat.card (Cong (ringAlg Pairs)) = 4 ∧
      Nat.card (Cong (ringAlg ℚ)) = 2) ∧
    (∀ (σ : Signature.{0}) (A : Alg.{0, u} σ), (∃ α : Cong A, ∀ a b, α.rel a b ↔ a = b) ∧
      ∃ α : Cong A, ∀ a b, α.rel a b) ∧
    (∀ (G : Type u) [AddCommGroup G],
      (∀ α β : Cong (abAlg G), {x : G | α.rel x (0 : G)} = {x : G | β.rel x (0 : G)} → α = β) ∧
      ∀ I : Set G, (∃ α : Cong (abAlg G), {x : G | α.rel x (0 : G)} = I) ↔
        ∃ H : AddSubgroup G, (H : Set G) = I) ∧
    (∀ (R : Type u) [Ring R],
      (∀ α β : Cong (ringAlg R), {x : R | α.rel x (0 : R)} = {x : R | β.rel x (0 : R)} → α = β) ∧
      ∀ I : Set R, (∃ α : Cong (ringAlg R), {x : R | α.rel x (0 : R)} = I) ↔ IsIdeal I) ∧
    ({I : Set Pairs | ∃ H : AddSubgroup Pairs, (H : Set Pairs) = I} =
        {{(0, 0)}, Set.univ, {(0, 0), (1, 0)}, {(0, 0), (0, 1)}, {(0, 0), (1, 1)}} ∧
      {I : Set Pairs | IsIdeal I} =
        {{(0, 0)}, Set.univ, {(0, 0), (1, 0)}, {(0, 0), (0, 1)}} ∧
      ((1, 0) * (1, 1) : Pairs) ∉ ({(0, 0), (1, 1)} : Set Pairs) ∧
      ¬ IsIdeal ({(0, 0), (1, 1)} : Set Pairs)) ∧
    ∀ I : Set ℚ, IsIdeal I → ∀ x ∈ I, x ≠ 0 → 1 / x * x = 1 ∧ 1 ∈ I ∧ I = Set.univ := by
  have hG := sets_eq (p := fun I => ∃ H : AddSubgroup Pairs, (H : Set Pairs) = I) pairs_subgroups
  have hR := sets_eq (p := IsIdeal) pairs_ideals
  have hno : ((1, 0) * (1, 1) : Pairs) ∉ ({(0, 0), (1, 1)} : Set Pairs) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  refine ⟨⟨?_, ?_, ?_⟩, fun σ A => ⟨⟨eqCong A, fun _ _ => Iff.rfl⟩,
      ⟨⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
        fun _ _ _ _ => trivial⟩, fun _ _ => trivial⟩⟩,
    fun G _ => ⟨ab_known, ab_occurs⟩, fun R _ => ⟨ring_known, ring_case⟩,
    ⟨?_, ?_, hno, fun h => hno (h.left (1, 0) (1, 1) (Or.inr rfl))⟩,
    fun I hI x hx h => rat_ideal hI hx h⟩
  · rw [card_eq (fun α : Cong (abAlg Pairs) => {x : Pairs | α.rel x (0 : Pairs)}) ab_known]
    simp only [ab_occurs]
    exact hG.2
  · rw [card_eq (fun α : Cong (ringAlg Pairs) => {x : Pairs | α.rel x (0 : Pairs)}) ring_known]
    simp only [ring_case]
    exact hR.2
  · rw [card_eq (fun α : Cong (ringAlg ℚ) => {x : ℚ | α.rel x (0 : ℚ)}) ring_known]
    simp only [ring_case]
    rw [rat_ideals, Set.ncard_pair]
    intro h
    have : (1 : ℚ) ∈ ({0} : Set ℚ) := h ▸ Set.mem_univ 1
    exact one_ne_zero this
  · rw [hG.1]
    simp [Set.image_insert_eq]
  · rw [hR.1]
    simp [Set.image_insert_eq]

/-! ### Class sizes in a group

Mathlib's `Con G` is the congruence of the question: an equivalence relation on `G` in which related
factors give related products. -/

/-- The class of `a`. -/
def cls {G : Type u} [Group G] (c : Con G) (a : G) : Set G := {b | c a b}

instance {G : Type u} [Group G] [Finite G] (c : Con G) :
    Finite c.Quotient := Quotient.finite _

/-- The list of the sizes of the classes, one entry for each class, in no order. -/
noncomputable def sizes {G : Type u} [Group G] [Finite G] (c : Con G) : Multiset ℕ :=
  letI := Fintype.ofFinite c.Quotient
  (Finset.univ : Finset c.Quotient).val.map fun q => {b : G | (b : c.Quotient) = q}.ncard

/-- The list occurs for some group with `12` elements. -/
def Occurs (l : Multiset ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (c : Con G), Nat.card G = 12 ∧ sizes c = l

/-- `n ↦ an` matches the class of the neutral element with the class of `a`. -/
lemma cls_bij {G : Type u} [Group G] (c : Con G) (a : G) :
    Set.BijOn (fun n => a * n) (cls c 1) (cls c a) := by
  refine ⟨fun n (hn : c 1 n) => ?_, (mul_right_injective a).injOn, fun b (hb : c a b) => ?_⟩
  · have := c.mul (c.refl a) hn
    rwa [mul_one] at this
  · refine ⟨a⁻¹ * b, ?_, mul_inv_cancel_left a b⟩
    have := c.mul (c.refl a⁻¹) hb
    rwa [inv_mul_cancel] at this

lemma ncard_cls {G : Type u} [Group G] (c : Con G) (a : G) : (cls c a).ncard = (cls c 1).ncard := by
  rw [← (cls_bij c a).image_eq, Set.ncard_image_of_injective _ (mul_right_injective a)]

lemma ncard_fibre {G : Type u} [Group G] (c : Con G) (q : c.Quotient) :
    {b : G | (b : c.Quotient) = q}.ncard = (cls c 1).ncard := by
  induction q using Con.induction_on with
  | H a =>
    rw [← ncard_cls c a]
    congr 1
    ext b
    exact (c.eq).trans ⟨c.symm, c.symm⟩

/-- All entries of the list are the size of the class of the neutral element. -/
lemma sizes_eq {G : Type u} [Group G] [Finite G] (c : Con G) :
    sizes c = Multiset.replicate (Nat.card c.Quotient) (cls c 1).ncard := by
  let _ := Fintype.ofFinite c.Quotient
  rw [Multiset.eq_replicate]
  constructor
  · rw [sizes, Multiset.card_map, Nat.card_eq_fintype_card]
    rfl
  · intro b hb
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.mp hb
    exact ncard_fibre c q

lemma card_mul {G : Type u} [Group G] [Finite G] (c : Con G) :
    Nat.card c.Quotient * (cls c 1).ncard = Nat.card G := by
  let _ := Fintype.ofFinite c.Quotient
  let _ := Fintype.ofFinite G
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ (α := G),
    Finset.card_eq_sum_card_fiberwise (f := fun b : G => (b : c.Quotient)) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)),
    Finset.sum_const_nat (m := (cls c 1).ncard), Finset.card_univ]
  intro q _
  rw [← ncard_fibre c q, ← Set.ncard_coe_finset]
  simp

/-- The remainders modulo `12` with addition, written as a group with a product. -/
abbrev Hours : Type := Multiplicative (ZMod 12)

/-- The remainder modulo `d` of a remainder modulo `12`. -/
def remHom {d : ℕ} (h : d ∣ 12) : Hours →* Multiplicative (ZMod d) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom h (ZMod d)).toAddMonoidHom

/-- The congruence "same remainder modulo `d`" on the remainders modulo `12`. -/
def sameRem {d : ℕ} (h : d ∣ 12) : Con Hours := Con.ker (remHom h)

lemma sizes_sameRem {d s : ℕ} (h : d ∣ 12) (hs : d * s = 12) :
    sizes (sameRem h) = Multiset.replicate d s := by
  have surj : Function.Surjective (remHom h) := fun y => by
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective h y.toAdd
    exact ⟨Multiplicative.ofAdd x, congrArg Multiplicative.ofAdd hx⟩
  have hq : Nat.card (sameRem h).Quotient = d :=
    (Nat.card_congr (Con.quotientKerEquivOfSurjective (remHom h) surj).toEquiv).trans
      (Nat.card_zmod d)
  have hm := card_mul (sameRem h)
  rw [hq, show Nat.card Hours = 12 from Nat.card_zmod 12] at hm
  have hd : 0 < d := Nat.pos_of_dvd_of_pos h (by norm_num)
  rw [sizes_eq, hq, Nat.eq_of_mul_eq_mul_left hd (hm.trans hs.symm)]

lemma not_occurs {l : Multiset ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (h : x ≠ y) : ¬ Occurs l := by
  rintro ⟨G, _, _, c, -, rfl⟩
  rw [sizes_eq] at hx hy
  exact h ((Multiset.eq_of_mem_replicate hx).trans (Multiset.eq_of_mem_replicate hy).symm)

/-- Drill `dev.alg.structures.quotient.what-one-may-forget/sizes-in-a-group`. The lists `4, 4, 4`
(option 0), `6, 6` (option 2) and twelve times `1` (option 3) occur for some group with `12` elements;
`1, 11` (option 1) and `2, 4, 6` (option 4) occur for none. In every group, finite or not, `n ↦ an`
matches the class of the neutral element with the class of `a`. On the remainders modulo `12` with `+`
the relations "same remainder modulo `3`", "same remainder modulo `2`" and equality are congruences with
the three lists. -/
theorem sizes_in_a_group :
    (Occurs {4, 4, 4} ∧ ¬ Occurs {1, 11} ∧ Occurs {6, 6} ∧ Occurs (Multiset.replicate 12 1) ∧
      ¬ Occurs {2, 4, 6}) ∧
    (∀ (G : Type u) [Group G] (c : Con G) (a : G),
      Set.BijOn (fun n => a * n) {b | c 1 b} {b | c a b}) ∧
    ((∃ c : Con Hours, (∀ a b, c a b ↔ a.toAdd.val % 3 = b.toAdd.val % 3) ∧ sizes c = {4, 4, 4}) ∧
      (∃ c : Con Hours, (∀ a b, c a b ↔ a.toAdd.val % 2 = b.toAdd.val % 2) ∧ sizes c = {6, 6}) ∧
      ∃ c : Con Hours, (∀ a b, c a b ↔ a = b) ∧ sizes c = Multiset.replicate 12 1) := by
  have r3 : ∀ a b : ZMod 12, ((ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3)) a =
      (ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3)) b) ↔ a.val % 3 = b.val % 3 := by decide
  have r2 : ∀ a b : ZMod 12, ((ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2)) a =
      (ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2)) b) ↔ a.val % 2 = b.val % 2 := by decide
  have r12 : ∀ a b : ZMod 12, ((ZMod.castHom (by decide : 12 ∣ 12) (ZMod 12)) a =
      (ZMod.castHom (by decide : 12 ∣ 12) (ZMod 12)) b) ↔ a = b := by decide
  have h3 : ∃ c : Con Hours, (∀ a b, c a b ↔ a.toAdd.val % 3 = b.toAdd.val % 3) ∧
      sizes c = {4, 4, 4} := ⟨sameRem (d := 3) (by decide), r3, sizes_sameRem _ (s := 4) rfl⟩
  have h2 : ∃ c : Con Hours, (∀ a b, c a b ↔ a.toAdd.val % 2 = b.toAdd.val % 2) ∧
      sizes c = {6, 6} := ⟨sameRem (d := 2) (by decide), r2, sizes_sameRem _ (s := 6) rfl⟩
  have h1 : ∃ c : Con Hours, (∀ a b, c a b ↔ a = b) ∧ sizes c = Multiset.replicate 12 1 :=
    ⟨sameRem (d := 12) (by decide), r12, sizes_sameRem _ (s := 1) rfl⟩
  have occ {l : Multiset ℕ} {c : Con Hours} (h : sizes c = l) : Occurs l :=
    ⟨Hours, inferInstance, inferInstance, c, Nat.card_zmod 12, h⟩
  exact ⟨⟨occ h3.choose_spec.2, not_occurs (x := 1) (y := 11) (by simp) (by simp) (by norm_num),
      occ h2.choose_spec.2, occ h1.choose_spec.2,
      not_occurs (x := 2) (y := 4) (by simp) (by simp) (by norm_num)⟩,
    fun G _ c a => cls_bij c a, h3, h2, h1⟩

/-! ### What else is glued? -/

/-- The divisors of `12`. -/
abbrev Div : Type := {d : ℕ // d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)}

lemma gcd_mem : ∀ x y : Div, Nat.gcd x.1 y.1 ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by decide
lemma lcm_mem : ∀ x y : Div, Nat.lcm x.1 y.1 ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by decide

/-- The greatest common divisor. -/
def gcd' (x y : Div) : Div := ⟨Nat.gcd x.1 y.1, gcd_mem x y⟩
/-- The least common multiple. -/
def lcm' (x y : Div) : Div := ⟨Nat.lcm x.1 y.1, lcm_mem x y⟩

/-- The divisors of `12` with the greatest common divisor and the least common multiple. -/
def divAlg : Alg.{0, 0} latSig where
  carrier := Div
  op
    | .meet, a => gcd' (a (0 : Fin 2)) (a (1 : Fin 2))
    | .join, a => lcm' (a (0 : Fin 2)) (a (1 : Fin 2))

/-- The exponent `i` of a divisor `2 ^ i * 3 ^ j`. -/
def expTwo (d : Div) : Fin 3 := if 4 ∣ d.1 then 2 else if 2 ∣ d.1 then 1 else 0
/-- The exponent `j` of a divisor `2 ^ i * 3 ^ j`. -/
def expThree (d : Div) : Fin 2 := if 3 ∣ d.1 then 1 else 0
/-- Is `i` positive? This is the smaller of `i` and `1`. -/
def even' (d : Div) : Fin 2 := if 2 ∣ d.1 then 1 else 0

/-- A map that takes the two keys to the smaller and the larger value is a homomorphism. -/
def divHom {L : Type} [Lattice L] (f : Div → L) (hg : ∀ x y, f (gcd' x y) = f x ⊓ f y)
    (hl : ∀ x y, f (lcm' x y) = f x ⊔ f y) : Hom divAlg (latAlg L) where
  toFun := f
  map_op
    | .meet, _ => hg _ _
    | .join, _ => hl _ _

/-- First gluing: keep `i`. -/
def keep1 : Hom divAlg (latAlg (Fin 3)) := divHom expTwo (by decide) (by decide)
/-- Second gluing: keep `j`, and whether `i` is positive. -/
def keep2 : Hom divAlg (latAlg (Fin 2 × Fin 2)) :=
  divHom (fun d => (even' d, expThree d)) (by decide) (by decide)
/-- Third gluing: keep only whether `i` is positive. -/
def keep3 : Hom divAlg (latAlg (Fin 2)) := divHom even' (by decide) (by decide)

section
variable (θ : Cong divAlg)

lemma rel_gcd {x y x' y' : Div} (z : Div) (h : θ.rel x y) (hx : gcd' x z = x' := by decide)
    (hy : gcd' y z = y' := by decide) : θ.rel x' y' := by
  subst hx hy
  exact θ.respects LatSym.meet ![x, z] ![y, z] (Fin.forall_fin_two.mpr ⟨h, θ.equiv.refl z⟩)

lemma rel_lcm {x y x' y' : Div} (z : Div) (h : θ.rel x y) (hx : lcm' x z = x' := by decide)
    (hy : lcm' y z = y' := by decide) : θ.rel x' y' := by
  subst hx hy
  exact θ.respects LatSym.join ![x, z] ![y, z] (Fin.forall_fin_two.mpr ⟨h, θ.equiv.refl z⟩)

lemma rel_to {x y y' : Div} (h : θ.rel x y) (e : y = y' := by decide) : θ.rel x y' := e ▸ h

lemma refl_to {x y : Div} (e : x = y := by decide) : θ.rel x y := e ▸ θ.equiv.refl x
end

/-- A short name for a divisor. -/
abbrev dv (n : ℕ) (h : n ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by decide) : Div := ⟨n, h⟩

lemma spread1 (θ : Cong divAlg) (h : θ.rel (dv 1) (dv 3)) :
    θ.rel (dv 2) (dv 6) ∧ θ.rel (dv 4) (dv 12) := ⟨rel_lcm θ (dv 2) h, rel_lcm θ (dv 4) h⟩

lemma spread2 (θ : Cong divAlg) (h : θ.rel (dv 2) (dv 4)) : θ.rel (dv 6) (dv 12) :=
  rel_lcm θ (dv 3) h

lemma spread3 (θ : Cong divAlg) (h : θ.rel (dv 4) (dv 6)) :
    θ.rel (dv 4) (dv 2) ∧ θ.rel (dv 4) (dv 12) ∧ θ.rel (dv 1) (dv 3) :=
  ⟨rel_gcd θ (dv 4) h, rel_lcm θ (dv 4) h, rel_gcd θ (dv 3) h⟩

/-- If every element is related to its representative `ρ x`, and `f` tells different representatives
apart, then the kernel of `f` is contained in `θ`. -/
lemma ker_le {L : Type} [Lattice L] (f : Hom divAlg (latAlg L)) (θ : Cong divAlg) (ρ : Div → Div)
    (h : ∀ x : Div, θ.rel x (ρ x)) (hρ : ∀ x y : Div, f x = f y → ρ x = ρ y) : ker f ≤ θ := by
  intro x y (hxy : f x = f y)
  have := h x
  rw [hρ x y hxy] at this
  exact θ.equiv.trans this (θ.equiv.symm (h y))

lemma forall_div {p : Div → Prop} (h1 : p (dv 1)) (h2 : p (dv 2)) (h3 : p (dv 3)) (h4 : p (dv 4))
    (h6 : p (dv 6)) (h12 : p (dv 12)) : ∀ x, p x := by
  rintro ⟨n, hn⟩
  have := hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

lemma least1 : IsLeast {θ : Cong divAlg | θ.rel (dv 1) (dv 3)} (ker keep1) := by
  refine ⟨by change expTwo (dv 1) = expTwo (dv 3); decide, fun θ (h : θ.rel (dv 1) (dv 3)) => ?_⟩
  obtain ⟨h2, h4⟩ := spread1 θ h
  exact ker_le keep1 θ (fun x => lcm' x (dv 3))
    (forall_div (rel_to θ h) (rel_to θ h2) (refl_to θ) (rel_to θ h4) (refl_to θ) (refl_to θ))
    (show ∀ x y, expTwo x = expTwo y → lcm' x (dv 3) = lcm' y (dv 3) by decide)

lemma least2 : IsLeast {θ : Cong divAlg | θ.rel (dv 2) (dv 4)} (ker keep2) := by
  refine ⟨by change (even' (dv 2), expThree (dv 2)) = (even' (dv 4), expThree (dv 4)); decide,
    fun θ (h : θ.rel (dv 2) (dv 4)) => ?_⟩
  exact ker_le keep2 θ (fun x => if 2 ∣ x.1 then lcm' x (dv 4) else x)
    (forall_div (refl_to θ) (rel_to θ h) (refl_to θ) (refl_to θ)
      (rel_to θ (spread2 θ h)) (refl_to θ))
    (show ∀ x y, (even' x, expThree x) = (even' y, expThree y) →
      (if 2 ∣ x.1 then lcm' x (dv 4) else x) = (if 2 ∣ y.1 then lcm' y (dv 4) else y) by decide)

lemma least3 : IsLeast {θ : Cong divAlg | θ.rel (dv 4) (dv 6)} (ker keep3) := by
  refine ⟨by change even' (dv 4) = even' (dv 6); decide, fun θ (h : θ.rel (dv 4) (dv 6)) => ?_⟩
  obtain ⟨h2, h12, h1⟩ := spread3 θ h
  exact ker_le keep3 θ (fun x => if 2 ∣ x.1 then dv 4 else dv 3)
    (forall_div (rel_to θ h1) (rel_to θ (θ.equiv.symm h2)) (refl_to θ) (refl_to θ)
      (rel_to θ (θ.equiv.symm h)) (rel_to θ (θ.equiv.symm h12)))
    (show ∀ x y, even' x = even' y →
      (if 2 ∣ x.1 then dv 4 else dv 3) = (if 2 ∣ y.1 then dv 4 else dv 3) by decide)

/-- The kernel of a homomorphism onto `B` has as many classes as `B` has elements. -/
lemma card_quotient_ker {σ : Signature.{0}} {A B : Alg.{0, 0} σ} (f : Hom A B)
    (hf : Function.Surjective f) : Nat.card (ker f).quotient = Nat.card B :=
  Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)

/-- Drill `dev.alg.structures.quotient.what-one-may-forget/glue-divisors`. There is a least congruence
with `1 ∼ 3`, one with `2 ∼ 4` and one with `4 ∼ 6`, and they have `3`, `4` and `2` classes. A least
one is the only one. The new pairs of the explanation are found in every such congruence. In the first
case the classes forget `j`; in the second, `1` and `3` stay alone; in the third they are `{1, 3}` and
`{2, 4, 6, 12}`. Each least congruence is the kernel of a map that takes the greatest common divisor and
the least common multiple to the minimum and the maximum, of the exponent `i`, or of `i` cut off at `1`
and `j`, or of `i` cut off at `1`. -/
theorem glue_divisors :
    ((∃ θ, IsLeast {θ : Cong divAlg | θ.rel (dv 1) (dv 3)} θ ∧ Nat.card θ.quotient = 3) ∧
      (∃ θ, IsLeast {θ : Cong divAlg | θ.rel (dv 2) (dv 4)} θ ∧ Nat.card θ.quotient = 4) ∧
      ∃ θ, IsLeast {θ : Cong divAlg | θ.rel (dv 4) (dv 6)} θ ∧ Nat.card θ.quotient = 2) ∧
    (∀ (S : Set (Cong divAlg)) (θ θ' : Cong divAlg), IsLeast S θ → IsLeast S θ' → θ = θ') ∧
    ((∀ d : ℕ, d ∣ 12 ↔ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) ∧
      (∀ d : Div, d.1 = 2 ^ (expTwo d).val * 3 ^ (expThree d).val) ∧
      ∀ d : Div, (even' d).val = min (expTwo d).val 1) ∧
    ((∀ θ : Cong divAlg, θ.rel (dv 1) (dv 3) → θ.rel (dv 2) (dv 6) ∧ θ.rel (dv 4) (dv 12)) ∧
      (∀ θ : Cong divAlg, θ.rel (dv 2) (dv 4) → θ.rel (dv 6) (dv 12)) ∧
      ∀ θ : Cong divAlg, θ.rel (dv 4) (dv 6) →
        θ.rel (dv 4) (dv 2) ∧ θ.rel (dv 4) (dv 12) ∧ θ.rel (dv 1) (dv 3)) ∧
    ((∀ θ, IsLeast {θ : Cong divAlg | θ.rel (dv 1) (dv 3)} θ →
        ∀ x y : Div, θ.rel x y ↔ expTwo x = expTwo y) ∧
      (∀ θ, IsLeast {θ : Cong divAlg | θ.rel (dv 2) (dv 4)} θ →
        (∀ x y : Div, θ.rel x y ↔ (even' x, expThree x) = (even' y, expThree y)) ∧
        (∀ x : Div, θ.rel (dv 1) x ↔ x = dv 1) ∧ ∀ x : Div, θ.rel (dv 3) x ↔ x = dv 3) ∧
      ∀ θ, IsLeast {θ : Cong divAlg | θ.rel (dv 4) (dv 6)} θ →
        (∀ x y : Div, θ.rel x y ↔ even' x = even' y) ∧
        (∀ x : Div, θ.rel (dv 1) x ↔ x = dv 1 ∨ x = dv 3) ∧
        ∀ x : Div, θ.rel (dv 2) x ↔ x = dv 2 ∨ x = dv 4 ∨ x = dv 6 ∨ x = dv 12) ∧
    ((∃ f : Hom divAlg (latAlg (Fin 3)), ∀ x : Div, f x = expTwo x) ∧
      (∃ f : Hom divAlg (latAlg (Fin 2 × Fin 2)), ∀ x : Div, f x = (even' x, expThree x)) ∧
      ∃ f : Hom divAlg (latAlg (Fin 2)), ∀ x : Div, f x = even' x) := by
  have uniq : ∀ (S : Set (Cong divAlg)) (θ θ' : Cong divAlg), IsLeast S θ → IsLeast S θ' → θ = θ' :=
    fun S θ θ' h h' => cong_le_antisymm (h.2 h'.1) (h'.2 h.1)
  refine ⟨⟨⟨_, least1, ?_⟩, ⟨_, least2, ?_⟩, ⟨_, least3, ?_⟩⟩, uniq,
    ⟨fun d => ?_, by decide, by decide⟩, ⟨spread1, spread2, spread3⟩, ⟨?_, ?_, ?_⟩,
    ⟨keep1, fun _ => rfl⟩, ⟨keep2, fun _ => rfl⟩, ⟨keep3, fun _ => rfl⟩⟩
  · exact (card_quotient_ker keep1 (show Function.Surjective expTwo by decide)).trans (Nat.card_fin 3)
  · refine (card_quotient_ker keep2 (show Function.Surjective fun d => (even' d, expThree d) by
      decide)).trans ?_
    change Nat.card (Fin 2 × Fin 2) = 4
    simp
  · exact (card_quotient_ker keep3 (show Function.Surjective even' by decide)).trans (Nat.card_fin 2)
  · rw [show ({1, 2, 3, 4, 6, 12} : Finset ℕ) = Nat.divisors 12 by decide, Nat.mem_divisors]
    simp
  · rintro θ h
    obtain rfl := uniq _ _ _ h least1
    exact fun _ _ => Iff.rfl
  · rintro θ h
    obtain rfl := uniq _ _ _ h least2
    refine ⟨fun _ _ => Iff.rfl, ?_, ?_⟩
    · change ∀ x, (even' (dv 1), expThree (dv 1)) = (even' x, expThree x) ↔ x = dv 1
      decide
    · change ∀ x, (even' (dv 3), expThree (dv 3)) = (even' x, expThree x) ↔ x = dv 3
      decide
  · rintro θ h
    obtain rfl := uniq _ _ _ h least3
    refine ⟨fun _ _ => Iff.rfl, ?_, ?_⟩
    · change ∀ x, even' (dv 1) = even' x ↔ x = dv 1 ∨ x = dv 3
      decide
    · change ∀ x, even' (dv 2) = even' x ↔ x = dv 2 ∨ x = dv 4 ∨ x = dv 6 ∨ x = dv 12
      decide

/-- On a chain an equivalence relation respects "the smaller" and "the larger" exactly if its classes
are intervals. -/
lemma respects_iff_interval {L : Type u} [LinearOrder L] (r : Setoid L) :
    Respects (latAlg L) r ↔ ∀ i j k : L, i < j → j < k → r i k → r j k := by
  constructor
  · intro h i j k hij hjk hik
    have := h LatSym.join ![i, j] ![k, j] (Fin.forall_fin_two.mpr ⟨hik, r.refl j⟩)
    change r (i ⊔ j) (k ⊔ j) at this
    rwa [sup_eq_right.mpr hij.le, sup_eq_left.mpr hjk.le] at this
  · intro h
    -- if `a ∼ b` and `c` lies between them, then `c ∼ a` and `c ∼ b`
    have mid : ∀ a b c : L, r a b → a < c → c < b → r a c := fun a b c hab h1 h2 =>
      r.trans hab (r.symm (h a c b h1 h2 hab))
    have one : ∀ a b c : L, r a b → r (a ⊓ c) (b ⊓ c) ∧ r (a ⊔ c) (b ⊔ c) := by
      have main : ∀ a b c : L, a ≤ b → r a b → r (a ⊓ c) (b ⊓ c) ∧ r (a ⊔ c) (b ⊔ c) := by
        intro a b c hle hab
        rcases le_or_gt c a with h1 | h1
        · rw [inf_eq_right.mpr h1, inf_eq_right.mpr (h1.trans hle), sup_eq_left.mpr h1,
            sup_eq_left.mpr (h1.trans hle)]
          exact ⟨r.refl c, hab⟩
        · rcases le_or_gt b c with h2 | h2
          · rw [inf_eq_left.mpr h1.le, inf_eq_left.mpr h2, sup_eq_right.mpr h1.le,
              sup_eq_right.mpr h2]
            exact ⟨hab, r.refl c⟩
          · rw [inf_eq_left.mpr h1.le, inf_eq_right.mpr h2.le, sup_eq_right.mpr h1.le,
              sup_eq_left.mpr h2.le]
            exact ⟨mid a b c hab h1 h2, h a c b h1 h2 hab⟩
      intro a b c hab
      rcases le_total a b with hle | hle
      · exact main a b c hle hab
      · have := main b a c hle (r.symm hab)
        exact ⟨r.symm this.1, r.symm this.2⟩
    have two : ∀ a b c : L, r a b → r (c ⊓ a) (c ⊓ b) ∧ r (c ⊔ a) (c ⊔ b) := fun a b c hab => by
      simpa only [inf_comm c, sup_comm c] using one a b c hab
    rintro (_ | _) a b hab
    · have h0 := (one _ _ (a (1 : Fin 2)) (hab (0 : Fin 2))).1
      exact r.trans h0 (two _ _ (b (0 : Fin 2)) (hab (1 : Fin 2))).1
    · have h0 := (one _ _ (a (1 : Fin 2)) (hab (0 : Fin 2))).2
      exact r.trans h0 (two _ _ (b (0 : Fin 2)) (hab (1 : Fin 2))).2

/-- The chain with four elements, with "the smaller" and "the larger". Its elements `0, 1, 2, 3` stand
for the `1, 2, 3, 4` of the question. -/
abbrev chain : Alg.{0, 0} latSig := latAlg (Fin 4)

/-- At which of the three gaps is there no cut? The gap `g` lies between `g` and `g + 1`. -/
def joined (θ : Cong chain) (g : Fin 3) : Prop := θ.rel g.castSucc g.succ

lemma cong_interval (θ : Cong chain) (i j k : Fin 4) (hij : i < j) (hjk : j < k) (h : θ.rel i k) :
    θ.rel j k := (respects_iff_interval (L := Fin 4) θ.setoid).mp θ.respects i j k hij hjk h

/-- Two elements are related exactly if there is no cut between them. -/
def cuts (c : Fin 3 → Prop) : Setoid (Fin 4) where
  r a b := ∀ g : Fin 3, (a.val ≤ g.val ∧ g.val < b.val) ∨ (b.val ≤ g.val ∧ g.val < a.val) → c g
  iseqv := ⟨fun a g h => by omega, fun h g hg => h g hg.symm, fun {a b d} h k g hg => by
    by_cases hb : b.val ≤ g.val
    · by_cases ha : a.val ≤ g.val
      · exact k g (by omega)
      · exact h g (by omega)
    · by_cases ha : a.val ≤ g.val
      · exact h g (by omega)
      · exact k g (by omega)⟩

lemma joined_bijective : Function.Bijective joined := by
  constructor
  · intro θ θ' e
    have gap : ∀ g : Fin 3, θ.rel g.castSucc g.succ ↔ θ'.rel g.castSucc g.succ :=
      fun g => iff_of_eq (congrFun e g)
    -- from `a` upwards, one gap after the other
    have up : ∀ θ θ' : Cong chain,
        (∀ g : Fin 3, θ.rel g.castSucc g.succ ↔ θ'.rel g.castSucc g.succ) →
        ∀ (n : ℕ) (a b : Fin 4), b.val = a.val + n → θ.rel a b → θ'.rel a b := by
      intro θ θ' gap n
      induction n with
      | zero =>
        intro a b h _
        obtain rfl : a = b := Fin.ext (by omega)
        exact θ'.equiv.refl _
      | succ n ih =>
        intro a b h hab
        let g : Fin 3 := ⟨a.val, by omega⟩
        have ha : g.castSucc = a := rfl
        have step : θ.rel g.succ b := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · rw [show g.succ = b from Fin.ext (by simp [g]; omega)]
            exact θ.equiv.refl b
          · exact cong_interval θ a g.succ b (Fin.lt_def.mpr (by simp [g]))
              (Fin.lt_def.mpr (by simp [g]; omega)) hab
        have first : θ.rel g.castSucc g.succ := θ.equiv.trans hab (θ.equiv.symm step)
        exact θ'.equiv.trans ((gap g).mp first) (ih g.succ b (by simp [g]; omega) step)
    have both : ∀ θ θ' : Cong chain,
        (∀ g : Fin 3, θ.rel g.castSucc g.succ ↔ θ'.rel g.castSucc g.succ) →
        ∀ a b : Fin 4, θ.rel a b → θ'.rel a b := by
      intro θ θ' gap a b h
      rcases le_total a b with hle | hle
      · exact up θ θ' gap (b.val - a.val) a b (by have := Fin.le_def.mp hle; omega) h
      · exact θ'.equiv.symm (up θ θ' gap (a.val - b.val) b a
          (by have := Fin.le_def.mp hle; omega) (θ.equiv.symm h))
    exact cong_ext fun a b => ⟨both θ θ' gap a b, both θ' θ (fun g => (gap g).symm) a b⟩
  · intro c
    have h : Respects chain (cuts c) := (respects_iff_interval (cuts c)).mpr
      fun i j k hij hjk hik g hg => hik g (by
        have := Fin.lt_def.mp hij
        have := Fin.lt_def.mp hjk
        omega)
    refine ⟨⟨(cuts c).r, (cuts c).iseqv, h⟩, funext fun g => propext
      ⟨fun h => ?_, fun h g' hg' => ?_⟩⟩
    · exact h g (Or.inl ⟨le_rfl, by simp⟩)
    · obtain rfl : g' = g := Fin.ext (by simp at hg'; omega)
      exact h

/-- The least element is alone exactly if there is a cut at the first gap. -/
lemma alone_iff (θ : Cong chain) :
    (∀ x : Fin 4, θ.rel (0 : Fin 4) x → x = 0) ↔ ¬ joined θ 0 := by
  constructor
  · exact fun h k => absurd (h 1 k) (by decide)
  · intro h x hx
    by_contra hne
    have h0 : 0 < x.val := Nat.pos_of_ne_zero fun e => hne (Fin.ext e)
    rcases Nat.lt_or_ge 1 x.val with h1 | h1
    · exact h (θ.equiv.trans hx (θ.equiv.symm (cong_interval θ 0 1 x (by decide) h1 hx)))
    · obtain rfl : x = 1 := Fin.ext (by simp; omega)
      exact h hx

/-- Drill `dev.alg.structures.quotient.what-one-may-forget/same-heap-of-zero`. The chain with four
elements has `8` congruences for "the smaller" and "the larger", and in `4` of them the least element is
related to no other. On every chain an equivalence relation respects both operations exactly if
`i ∼ k` and `i < j < k` give `j ∼ k`, so exactly if its classes are intervals. On the four elements the
congruences match the ways to cut or not at each of the three gaps, one to one, and the least element
is alone exactly if the first gap is cut. So there are two different congruences in both of which the
least element is alone. -/
theorem same_heap_of_zero :
    (Nat.card (Cong chain) = 8 ∧
      Nat.card {θ : Cong chain // ∀ x : Fin 4, θ.rel (0 : Fin 4) x → x = 0} = 4) ∧
    (∀ (L : Type u) [LinearOrder L] (r : Setoid L),
      (∃ θ : Cong (latAlg L), ∀ a b : L, θ.rel a b ↔ r a b) ↔
        ∀ i j k : L, i < j → j < k → r i k → r j k) ∧
    (Function.Bijective (fun (θ : Cong chain) (g : Fin 3) => θ.rel g.castSucc g.succ) ∧
      ∀ θ : Cong chain, (∀ x : Fin 4, θ.rel (0 : Fin 4) x → x = 0) ↔
        ¬ θ.rel (0 : Fin 4) (1 : Fin 4)) ∧
    ∃ θ θ' : Cong chain, (∀ x : Fin 4, θ.rel (0 : Fin 4) x → x = 0) ∧
      (∀ x : Fin 4, θ'.rel (0 : Fin 4) x → x = 0) ∧ θ ≠ θ' := by
  classical
  let e : Cong chain ≃ (Fin 3 → Bool) :=
    (Equiv.ofBijective joined joined_bijective).trans
      (Equiv.arrowCongr (Equiv.refl _) Equiv.propEquivBool)
  have he : ∀ θ, (∀ x : Fin 4, θ.rel (0 : Fin 4) x → x = 0) ↔ e θ 0 = false := fun θ => by
    rw [alone_iff]
    simp [e, Equiv.propEquivBool]
  have c8 : Nat.card (Cong chain) = 8 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have c4 : Nat.card {θ : Cong chain // ∀ x : Fin 4, θ.rel (0 : Fin 4) x → x = 0} = 4 := by
    rw [Nat.card_congr (e.subtypeEquiv (q := fun c => c 0 = false) he), Nat.card_eq_fintype_card]
    decide
  refine ⟨⟨c8, c4⟩, fun L _ r => ?_, ⟨joined_bijective, alone_iff⟩, ?_⟩
  · rw [← respects_iff_interval]
    exact ⟨fun ⟨θ, h⟩ c a b hab => (h _ _).mp (θ.respects c a b fun i => (h _ _).mpr (hab i)),
      fun h => ⟨⟨r.r, r.iseqv, h⟩, fun _ _ => Iff.rfl⟩⟩
  · have : Finite {θ : Cong chain // ∀ x : Fin 4, θ.rel (0 : Fin 4) x → x = 0} :=
      Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial {θ : Cong chain // ∀ x : Fin 4, θ.rel (0 : Fin 4) x → x = 0} :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne
      {θ : Cong chain // ∀ x : Fin 4, θ.rel (0 : Fin 4) x → x = 0}
    exact ⟨x.1, y.1, x.2, y.2, fun h => hxy (Subtype.ext h)⟩

end Arche.Drills.Items.WhatOneMayForget
