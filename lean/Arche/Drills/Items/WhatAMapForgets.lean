import Arche.Lessons.First.W1Maps.InheritedQuotients
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.set.maps.quotient.what-a-map-forgets.yaml`.

An equivalence relation on `X` is a `Setoid X`, or a relation `r` with a proof of `Equivalence r`. Its
set of classes is `Quotient s`, and `Nat.card (Quotient s)` is the number of classes, if it is finite.
`Setoid.ker f` is the relation `f x = f y`. `IsLeast R S` (from `InheritedQuotients`) says that `S` is
an equivalence relation that holds for all pairs of `R`, and that every other such relation contains `S`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.WhatAMapForgets

open Function
open Arche.Lessons.First.W1Maps
open Arche.Lessons.First.W1Maps.InheritedQuotients (IsLeast generated_by_zigzags)

/-! ### Which law holds? -/

/-- Drill `dev.set.maps.quotient.what-a-map-forgets/which-are-equivalences`. On the integers, "`x - y`
is even" and "`x ^ 2 = y ^ 2`" are equivalence relations; "`x ≤ y`" and "`x` and `y` differ by at most
`1`" are not. The first says that the remainders on division by `2` agree. The second relation fails for
`1` and `2`, the third for `0`, `1`, `2`. A relation "the same value" always obeys the three laws. -/
theorem which_are_equivalences :
    Equivalence (fun x y : ℤ => Even (x - y)) ∧
    ¬ Equivalence (fun x y : ℤ => x ≤ y) ∧
    ¬ Equivalence (fun x y : ℤ => |x - y| ≤ 1) ∧
    Equivalence (fun x y : ℤ => x ^ 2 = y ^ 2) ∧
    (∀ x y : ℤ, Even (x - y) ↔ x % 2 = y % 2) ∧
    (∀ (X Y : Type*) (f : X → Y), Equivalence fun x y => f x = f y) ∧
    ((1 : ℤ) ≤ 2 ∧ ¬ (2 : ℤ) ≤ 1) ∧
    (|(0 : ℤ) - 1| ≤ 1 ∧ |(1 : ℤ) - 2| ≤ 1 ∧ ¬ |(0 : ℤ) - 2| ≤ 1) := by
  have rem : ∀ x y : ℤ, Even (x - y) ↔ x % 2 = y % 2 := fun x y => by
    rw [Int.even_iff]; omega
  refine ⟨?_, fun h => absurd (h.symm (show (1 : ℤ) ≤ 2 by decide)) (by decide), fun h => ?_,
    ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩, rem,
    fun X Y f => ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩, by decide, by decide⟩
  · simp only [rem]
    exact ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
  · exact absurd (h.trans (show |(0 : ℤ) - 1| ≤ 1 by decide) (show |(1 : ℤ) - 2| ≤ 1 by decide))
      (by decide)

/-- Drill `dev.set.maps.quotient.what-a-map-forgets/one-law-fails`. On the integers the relation
`x * y ≥ 0` is reflexive and symmetric, but not transitive, and so not an equivalence relation: take
`-1`, `0`, `1`. On the integers other than `0` it says that the signs agree, and it is an equivalence
relation. -/
theorem one_law_fails :
    (∀ x : ℤ, x * x ≥ 0) ∧
    (∀ x y : ℤ, x * y ≥ 0 → y * x ≥ 0) ∧
    (¬ ∀ x y z : ℤ, x * y ≥ 0 → y * z ≥ 0 → x * z ≥ 0) ∧
    ¬ Equivalence (fun x y : ℤ => x * y ≥ 0) ∧
    ((-1 : ℤ) * 0 ≥ 0 ∧ (0 : ℤ) * 1 ≥ 0 ∧ (-1 : ℤ) * 1 < 0) ∧
    (∀ x y : ℤ, x ≠ 0 → y ≠ 0 → (x * y ≥ 0 ↔ x.sign = y.sign)) ∧
    Equivalence (fun x y : {n : ℤ // n ≠ 0} => (x : ℤ) * y ≥ 0) := by
  have sgn : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → (x * y ≥ 0 ↔ x.sign = y.sign) := by
    intro x y hx hy
    rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k
    · simp [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg k, (mul_pos_of_neg_of_neg h k).le]
    · simp [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_one_of_pos k, mul_neg_of_neg_of_pos h k]
    · simp [Int.sign_eq_one_of_pos h, Int.sign_eq_neg_one_of_neg k, mul_neg_of_pos_of_neg h k]
    · simp [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos k, (mul_pos h k).le]
  refine ⟨mul_self_nonneg, fun x y h => by rwa [mul_comm], fun h => ?_, fun h => ?_, by decide,
    sgn, ⟨fun x => mul_self_nonneg _, fun {x y} h => by rwa [mul_comm], fun {x y z} h k => ?_⟩⟩
  · exact absurd (h (-1) 0 1 (by decide) (by decide)) (by decide)
  · exact absurd (h.trans (show (-1 : ℤ) * 0 ≥ 0 by decide) (show (0 : ℤ) * 1 ≥ 0 by decide))
      (by decide)
  · exact (sgn _ _ x.2 z.2).mpr (((sgn _ _ x.2 y.2).mp h).trans ((sgn _ _ y.2 z.2).mp k))

/-! ### Relation, pieces, map -/

/-- `f` sends each of four elements to the first element of its class. -/
abbrev IsRep (f : Fin 4 → Fin 4) : Prop := ∀ x, f x ≤ x ∧ f (f x) = f x

/-- The equivalence relations on a set with four elements, numbered by `e`, correspond to the maps
that send each element to the first element of its class. -/
theorem rep_bijective {X : Type*} (e : X ≃ Fin 4) :
    Bijective fun f : {f // IsRep f} => Setoid.ker (f.1 ∘ e) := by
  classical
  constructor
  · rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    have k : ∀ x y, f x = f y ↔ g x = g y := fun x y => by
      have := Setoid.ext_iff.mp h (e.symm x) (e.symm y)
      simpa [Setoid.ker_def] using this
    refine Subtype.ext (funext fun x => le_antisymm ?_ ?_)
    · have : f x = f (g x) := (k _ _).mpr (hg x).2.symm
      exact this.le.trans (hf (g x)).1
    · have : g x = g (f x) := (k _ _).mp (hf x).2.symm
      exact this.le.trans (hg (f x)).1
  · intro s
    let c : Fin 4 → Finset (Fin 4) := fun x => Finset.univ.filter fun y => s (e.symm x) (e.symm y)
    have hc : ∀ x, (c x).Nonempty := fun x => ⟨x, by simp [c]⟩
    let f : Fin 4 → Fin 4 := fun x => (c x).min' (hc x)
    have mem : ∀ x, s (e.symm x) (e.symm (f x)) := fun x => by
      have := (c x).min'_mem (hc x)
      simpa [c] using this
    have eq : ∀ x y, s (e.symm x) (e.symm y) → f x = f y := fun x y h => by
      have : c x = c y := by
        ext z
        simp only [c, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun k => s.trans' (s.symm' h) k, fun k => s.trans' h k⟩
      simp only [f, this]
    refine ⟨⟨f, fun x => ⟨Finset.min'_le _ _ (by simp [c]), (eq _ _ (mem x)).symm⟩⟩, ?_⟩
    refine Setoid.ext fun x y => ⟨fun h => ?_, fun h => ?_⟩
    · have h' : f (e x) = f (e y) := h
      have a := mem (e x)
      have b := mem (e y)
      rw [h'] at a
      simpa using s.trans' a (s.symm' b)
    · exact eq _ _ (by simpa using h)

/-- The relation `s` leaves some element alone in its class. -/
def SomeAlone {X : Type*} (s : Setoid X) : Prop := ∃ x, ∀ y, s x y → y = x

/-- The relation `s` cuts the set into pairs: every element has exactly one other element in its class. -/
def AllInPairs {X : Type*} (s : Setoid X) : Prop := ∀ x, ∃ y, y ≠ x ∧ ∀ z, s x z ↔ z = x ∨ z = y

/-- The relation `s` puts two different elements `x` and `y` into one class and leaves every other
element alone. -/
def OnePair {X : Type*} (s : Setoid X) : Prop :=
  ∃ x y, x ≠ y ∧ ∀ u v, s u v ↔ u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)

/-- Drill `dev.set.maps.quotient.what-a-map-forgets/sort-four`. On every set with four elements there are
`1`, `7`, `6`, `1` equivalence relations with one, two, three and four classes, and `15` in all. Of the
seven, `4` leave an element alone and `3` form two pairs. Three classes means that two elements share a
class and the others are alone, and there are `6` sets of two elements. -/
theorem sort_four (X : Type*) (hX : Nat.card X = 4) :
    Nat.card {s : Setoid X // Nat.card (Quotient s) = 1} = 1 ∧
    Nat.card {s : Setoid X // Nat.card (Quotient s) = 2} = 7 ∧
    Nat.card {s : Setoid X // Nat.card (Quotient s) = 3} = 6 ∧
    Nat.card {s : Setoid X // Nat.card (Quotient s) = 4} = 1 ∧
    Nat.card (Setoid X) = 15 ∧
    Nat.card {s : Setoid X // Nat.card (Quotient s) = 2 ∧ SomeAlone s} = 4 ∧
    Nat.card {s : Setoid X // Nat.card (Quotient s) = 2 ∧ AllInPairs s} = 3 ∧
    (∀ s : Setoid X, Nat.card (Quotient s) = 2 → (SomeAlone s ↔ ¬ AllInPairs s)) ∧
    (∀ s : Setoid X, Nat.card (Quotient s) = 3 ↔ OnePair s) ∧
    Nat.card {p : Finset X // p.card = 2} = 6 := by
  classical
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite X
  have e : X ≃ Fin 4 := (Finite.equivFinOfCardEq hX)
  have B := rep_bijective e
  -- the predicates, read on the maps to the first elements
  have cls : ∀ f : Fin 4 → Fin 4,
      Nat.card (Quotient (Setoid.ker (f ∘ e))) = (Finset.univ.image f).card := fun f => by
    rw [Nat.card_congr (Setoid.quotientKerEquivRange (f ∘ e)), e.surjective.range_comp,
      Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    simp
  have alone : ∀ f : Fin 4 → Fin 4,
      SomeAlone (Setoid.ker (f ∘ e)) ↔ ∃ x, ∀ y, f x = f y → y = x := fun f => by
    simp only [SomeAlone, Setoid.ker_def, comp_apply, e.exists_congr_left, e.forall_congr_left,
      e.apply_symm_apply, e.symm.injective.eq_iff]
  have pairs : ∀ f : Fin 4 → Fin 4, AllInPairs (Setoid.ker (f ∘ e)) ↔
      ∀ x, ∃ y, y ≠ x ∧ ∀ z, f x = f z ↔ z = x ∨ z = y := fun f => by
    simp only [AllInPairs, Setoid.ker_def, comp_apply, e.exists_congr_left, e.forall_congr_left,
      e.apply_symm_apply, e.symm.injective.eq_iff, ne_eq]
  have one : ∀ f : Fin 4 → Fin 4, OnePair (Setoid.ker (f ∘ e)) ↔
      ∃ x y, x ≠ y ∧ ∀ u v, f u = f v ↔ u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := fun f => by
    simp only [OnePair, Setoid.ker_def, comp_apply, e.exists_congr_left, e.forall_congr_left,
      e.apply_symm_apply, e.symm.injective.eq_iff, ne_eq]
  have count : ∀ (P : Setoid X → Prop) (Q : (Fin 4 → Fin 4) → Prop) [DecidablePred Q],
      (∀ f, P (Setoid.ker (f ∘ e)) ↔ Q f) →
      Nat.card {s // P s} = Fintype.card {f : {f // IsRep f} // Q f.1} := fun P Q _ h => by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr ((Equiv.ofBijective _ B).subtypeEquiv fun f => (h f.1).symm)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s => ?_, fun s => ?_, ?_⟩
  · rw [count _ (fun f => (Finset.univ.image f).card = 1) fun f => by rw [cls]]; decide +kernel
  · rw [count _ (fun f => (Finset.univ.image f).card = 2) fun f => by rw [cls]]; decide +kernel
  · rw [count _ (fun f => (Finset.univ.image f).card = 3) fun f => by rw [cls]]; decide +kernel
  · rw [count _ (fun f => (Finset.univ.image f).card = 4) fun f => by rw [cls]]; decide +kernel
  · rw [← Nat.card_congr (Equiv.ofBijective _ B), Nat.card_eq_fintype_card]; decide +kernel
  · rw [count _ (fun f => (Finset.univ.image f).card = 2 ∧ ∃ x, ∀ y, f x = f y → y = x)
      fun f => by rw [cls, alone]]
    decide +kernel
  · rw [count _ (fun f => (Finset.univ.image f).card = 2 ∧
      ∀ x, ∃ y, y ≠ x ∧ ∀ z, f x = f z ↔ z = x ∨ z = y) fun f => by rw [cls, pairs]]
    decide +kernel
  · obtain ⟨⟨f, hf⟩, rfl⟩ := B.2 s
    simp only [cls, alone, pairs]
    revert f
    decide +kernel
  · obtain ⟨⟨f, hf⟩, rfl⟩ := B.2 s
    simp only [cls, one]
    revert f
    decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, ← Nat.card_eq_fintype_card, hX]
    rfl

/-- Drill `dev.set.maps.quotient.what-a-map-forgets/same-fibres`. Let `f x = f x'` hold exactly if
`g x = g x'` holds. Then `f` is injective exactly if `g` is, and there is a bijection from the values of
`f` to the values of `g` that sends `f x` to `g x`. Neither `f = g` nor "if `f` is surjective, so is `g`"
follows: on the natural numbers take `n ↦ n` and `n ↦ n + 1`. A map is injective exactly if every class
of the relation `f x = f y` has one element. -/
theorem same_fibres :
    (∀ (X Y Z : Type*) (f : X → Y) (g : X → Z), (∀ x x', f x = f x' ↔ g x = g x') →
      (Injective f → Injective g) ∧ (Injective g → Injective f) ∧
      ∃ b : Set.range f → Set.range g, Bijective b ∧ ∀ x, b ⟨f x, x, rfl⟩ = ⟨g x, x, rfl⟩) ∧
    (¬ ∀ (X Y : Type) (f g : X → Y), (∀ x x', f x = f x' ↔ g x = g x') → f = g) ∧
    (¬ ∀ (X Y Z : Type) (f : X → Y) (g : X → Z), (∀ x x', f x = f x' ↔ g x = g x') →
      Surjective f → Surjective g) ∧
    ∀ (X Y : Type*) (f : X → Y), Injective f ↔ ∀ x, {y | f x = f y} = {x} := by
  have ex : ∀ x x' : ℕ, id x = id x' ↔ x + 1 = x' + 1 := fun x x' => by simp
  refine ⟨fun X Y Z f g h => ⟨fun i x y e => i ((h x y).mpr e), fun i x y e => i ((h x y).mp e), ?_⟩,
    fun H => ?_, fun H => ?_, fun X Y f => ⟨fun i x => ?_, fun H x y e => ?_⟩⟩
  · have val : ∀ x, g (Classical.choose (⟨x, rfl⟩ : ∃ t, f t = f x)) = g x := fun x =>
      (h _ _).mp (Classical.choose_spec (⟨x, rfl⟩ : ∃ t, f t = f x))
    refine ⟨fun y => ⟨g (Classical.choose y.2), _, rfl⟩, ⟨?_, ?_⟩, fun x => Subtype.ext (val x)⟩
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ e
      have e' := congrArg Subtype.val e
      exact Subtype.ext ((h x y).mpr ((val x).symm.trans (e'.trans (val y))))
    · rintro ⟨_, x, rfl⟩
      exact ⟨⟨f x, x, rfl⟩, Subtype.ext (val x)⟩
  · exact absurd (congrFun (H ℕ ℕ id (fun n => n + 1) ex) 0) (by decide)
  · obtain ⟨n, hn⟩ := H ℕ ℕ ℕ id (fun n => n + 1) ex surjective_id 0
    exact Nat.succ_ne_zero n hn
  · ext y
    exact ⟨fun e => (i e).symm, fun e => congrArg f (Set.mem_singleton_iff.mp e).symm⟩
  · have : y ∈ ({x} : Set X) := H x ▸ e
    exact (Set.mem_singleton_iff.mp this).symm

/-! ### Is it well defined? -/

/-- The result of the rule `r`, which is given for `a / b` in terms of the positive whole numbers `a` and
`b`, depends only on the number `a / b`: two ways of writing the same number give the same result. -/
def DependsOnNumber (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → (a : ℚ) / b = (c : ℚ) / d → r a b = r c d

/-- Drill `dev.set.maps.quotient.what-a-map-forgets/fraction-rules`. The results `a² / b²` and
`(a² + b²) / (a b)` depend only on the number `x = a / b`: they are `x²` and `x + 1 / x`. The results
`(a + 1) / (b + 1)` and `a b` do not: from `1/2 = 2/4` the first makes `2/3` and `3/5`, the second `2`
and `8`. -/
theorem fraction_rules :
    DependsOnNumber (fun a b => (a : ℚ) ^ 2 / (b : ℚ) ^ 2) ∧
    ¬ DependsOnNumber (fun a b => ((a : ℚ) + 1) / ((b : ℚ) + 1)) ∧
    DependsOnNumber (fun a b => ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) / ((a : ℚ) * b)) ∧
    ¬ DependsOnNumber (fun a b => (a : ℚ) * b) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → (a : ℚ) ^ 2 / (b : ℚ) ^ 2 = ((a : ℚ) / b) ^ 2 ∧
      ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) / ((a : ℚ) * b) = (a : ℚ) / b + 1 / ((a : ℚ) / b)) ∧
    ((1 : ℚ) / 2 = 2 / 4 ∧ ((1 : ℚ) + 1) / (2 + 1) = 2 / 3 ∧ ((2 : ℚ) + 1) / (4 + 1) = 3 / 5 ∧
      (2 : ℚ) / 3 ≠ 3 / 5 ∧ (1 : ℚ) * 2 = 2 ∧ (2 : ℚ) * 4 = 8) := by
  have val : ∀ a b : ℕ, 0 < a → 0 < b → (a : ℚ) ^ 2 / (b : ℚ) ^ 2 = ((a : ℚ) / b) ^ 2 ∧
      ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) / ((a : ℚ) * b) = (a : ℚ) / b + 1 / ((a : ℚ) / b) := by
    intro a b ha hb
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    exact ⟨by rw [div_pow], by field_simp⟩
  refine ⟨fun a b c d ha hb hc hd h => ?_, fun H => ?_, fun a b c d ha hb hc hd h => ?_, fun H => ?_,
    val, by norm_num⟩
  · simp only [(val a b ha hb).1, (val c d hc hd).1, h]
  · have := H 1 2 2 4 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    norm_num at this
  · simp only [(val a b ha hb).2, (val c d hc hd).2, h]
  · have := H 1 2 2 4 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    norm_num at this

/-- Two real numbers stand for the same direction, in degrees, if their difference is an integer
multiple of `360`. -/
def direction : Setoid ℝ where
  r α β := ∃ k : ℤ, α - β = 360 * k
  iseqv := ⟨fun α => ⟨0, by simp⟩, fun {α β} ⟨k, h⟩ => ⟨-k, by push_cast; linarith⟩,
    fun {α β γ} ⟨k, h⟩ ⟨l, m⟩ => ⟨k + l, by push_cast; linarith⟩⟩

theorem direction_iff (α β : ℝ) : direction α β ↔ ∃ k : ℤ, α - β = 360 * k := Iff.rfl

/-- The rule `r` for numbers is a rule for directions: there is a map on the set of directions that sends
the direction of `α` to the direction of `r α`. -/
def RuleForDirections (r : ℝ → ℝ) : Prop :=
  ∃ F : Quotient direction → Quotient direction,
    ∀ α, F (Quotient.mk direction α) = Quotient.mk direction (r α)

/-- A rule for numbers is a rule for directions exactly if it sends numbers for the same direction to
numbers for the same direction. -/
theorem ruleForDirections_iff (r : ℝ → ℝ) :
    RuleForDirections r ↔ ∀ α β, direction α β → direction (r α) (r β) := by
  constructor
  · rintro ⟨F, hF⟩ α β h
    have e : Quotient.mk direction α = Quotient.mk direction β := Quotient.sound h
    exact Quotient.exact (((hF α).symm.trans (congrArg F e)).trans (hF β))
  · intro h
    exact ⟨Quotient.lift (fun α => Quotient.mk direction (r α))
      fun α β k => Quotient.sound (h α β k), fun _ => rfl⟩

/-- Drill `dev.set.maps.quotient.what-a-map-forgets/angles`. Adding `90` and doubling are rules for
directions; taking the half or the third is not. If `α` changes by `360 k`, the four results change by
`360 k`, `720 k`, `180 k`, `120 k`. The numbers `0` and `360` stand for one direction, but their halves
`0` and `180` and their thirds `0` and `120` do not. -/
theorem angles :
    RuleForDirections (fun α => α + 90) ∧
    RuleForDirections (fun α => 2 * α) ∧
    ¬ RuleForDirections (fun α => α / 2) ∧
    ¬ RuleForDirections (fun α => α / 3) ∧
    (∀ (α : ℝ) (k : ℤ), (α + 360 * k + 90) - (α + 90) = 360 * k ∧
      2 * (α + 360 * k) - 2 * α = 720 * k ∧ (α + 360 * k) / 2 - α / 2 = 180 * k ∧
      (α + 360 * k) / 3 - α / 3 = 120 * k) ∧
    direction 0 360 ∧ ¬ direction (0 / 2) (360 / 2) ∧ ¬ direction (0 / 3) (360 / 3) ∧
    ((360 : ℝ) / 2 = 180 ∧ (360 : ℝ) / 3 = 120) := by
  have full : direction 0 360 := ⟨-1, by norm_num⟩
  have half : ¬ direction (0 / 2) (360 / 2) := by
    rintro ⟨k, hk⟩
    have : (2 * k : ℝ) = -1 := by linarith
    have : 2 * k = -1 := by exact_mod_cast this
    omega
  have third : ¬ direction (0 / 3) (360 / 3) := by
    rintro ⟨k, hk⟩
    have : (3 * k : ℝ) = -1 := by linarith
    have : 3 * k = -1 := by exact_mod_cast this
    omega
  simp only [ruleForDirections_iff]
  refine ⟨?_, ?_, fun H => half (H _ _ full), fun H => third (H _ _ full),
    fun α k => ⟨by ring, by ring, by ring, by ring⟩, full, half, third, by norm_num⟩
  · rintro α β ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro α β ⟨k, hk⟩
    exact ⟨2 * k, by push_cast; linarith⟩

/-! ### Three steps -/

/-- The set of the subsets of `{1, 2, 3}`. -/
abbrev Subsets := {A : Finset ℕ // A ∈ ({1, 2, 3} : Finset ℕ).powerset}

/-- The number of elements, as a map from the subsets of `{1, 2, 3}` to `{0, 1, 2, 3, 4, 5}`. -/
def size (A : Subsets) : Fin 6 :=
  ⟨A.1.card, lt_of_le_of_lt (Finset.card_le_card (Finset.mem_powerset.mp A.2)) (by decide)⟩

/-- Drill `dev.set.maps.quotient.what-a-map-forgets/subset-sizes`. The eight subsets of `{1, 2, 3}`,
related if they have equally many elements, form `4` classes. The largest classes have `3` elements, and
`2` elements of the target are not values, namely `4` and `5`. The classes over `0, 1, 2, 3` have
`1, 3, 3, 1` elements. -/
theorem subset_sizes :
    Nat.card (Quotient (Setoid.ker size)) = 4 ∧
    ((∃ A, {B | Setoid.ker size A B}.ncard = 3) ∧ ∀ A, {B | Setoid.ker size A B}.ncard ≤ 3) ∧
    {n | n ∉ Set.range size}.ncard = 2 ∧
    Nat.card Subsets = 8 ∧
    Set.range size = {0, 1, 2, 3} ∧ {n | n ∉ Set.range size} = {4, 5} ∧
    ({A | size A = 0}.ncard = 1 ∧ {A | size A = 1}.ncard = 3 ∧ {A | size A = 2}.ncard = 3 ∧
      {A | size A = 3}.ncard = 1) := by
  have cnt : ∀ (P : Subsets → Prop) [DecidablePred P],
      {A | P A}.ncard = (Finset.univ.filter P).card := fun P _ => by
    rw [← Set.ncard_coe_finset]; simp
  have ran : Set.range size = {0, 1, 2, 3} := by
    ext n
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert n
    decide +kernel
  have miss : {n | n ∉ Set.range size} = {4, 5} := by
    rw [ran]
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert n
    decide
  have fib : ∀ A, {B | Setoid.ker size A B}.ncard =
      (Finset.univ.filter fun B => size A = size B).card := fun A => cnt fun B => size A = size B
  refine ⟨?_, ⟨⟨⟨{1}, by decide⟩, ?_⟩, fun A => ?_⟩, ?_, ?_, ran, miss, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (Setoid.quotientKerEquivRange size), ran, Nat.card_coe_set_eq,
      show ({0, 1, 2, 3} : Set (Fin 6)) = (({0, 1, 2, 3} : Finset (Fin 6)) : Set (Fin 6)) by simp,
      Set.ncard_coe_finset]
    rfl
  · rw [fib]; decide +kernel
  · rw [fib]; revert A; decide +kernel
  · rw [miss, Set.ncard_pair (by decide)]
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  all_goals rw [cnt]; decide +kernel

/-- The maps with equal values on related elements correspond to the maps on the set of classes. -/
def mapsOnClasses {X Y : Type*} (s : Setoid X) :
    {f : X → Y // ∀ x y, s x y → f x = f y} ≃ (Quotient s → Y) where
  toFun f := Quotient.lift f.1 f.2
  invFun g := ⟨fun x => g (Quotient.mk s x), fun _ _ h => congrArg g (Quotient.sound h)⟩
  left_inv _ := rfl
  right_inv _ := funext fun q => Quotient.inductionOn q fun _ => rfl

/-- The maps with equal values exactly on related elements correspond to the injective maps on the set of
classes. -/
def injectiveOnClasses {X Y : Type*} (s : Setoid X) :
    {f : X → Y // ∀ x y, f x = f y ↔ s x y} ≃ {g : Quotient s → Y // Injective g} where
  toFun f := ⟨Quotient.lift f.1 fun x y h => (f.2 x y).mpr h, fun p q =>
    Quotient.inductionOn₂ p q fun x y h => Quotient.sound ((f.2 x y).mp h)⟩
  invFun g := ⟨fun x => g.1 (Quotient.mk s x), fun _ _ =>
    ⟨fun h => Quotient.exact (g.2 h), fun h => congrArg g.1 (Quotient.sound h)⟩⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun q => Quotient.inductionOn q fun _ => rfl)

/-- Drill `dev.set.maps.quotient.what-a-map-forgets/maps-on-classes`. For every equivalence relation with
`3` classes on a set `X` with `6` elements, and every `Y` with `5` elements, `125` maps have equal values
on related elements, and `60` have equal values exactly on related elements. They correspond to all maps,
and to the injective maps, from the set of classes to `Y`. Such a relation exists. -/
theorem maps_on_classes :
    (∀ (X Y : Type*) (s : Setoid X), Nat.card X = 6 → Nat.card (Quotient s) = 3 → Nat.card Y = 5 →
      Nat.card {f : X → Y // ∀ x y, s x y → f x = f y} = 125 ∧
      Nat.card {f : X → Y // ∀ x y, f x = f y ↔ s x y} = 60 ∧
      Nonempty ({f : X → Y // ∀ x y, s x y → f x = f y} ≃ (Quotient s → Y)) ∧
      Nonempty ({f : X → Y // ∀ x y, f x = f y ↔ s x y} ≃ {g : Quotient s → Y // Injective g})) ∧
    (5 ^ 3 = 125 ∧ 5 * 4 * 3 = 60) ∧
    ∃ s : Setoid (Fin 6), Nat.card (Quotient s) = 3 := by
  classical
  refine ⟨fun X Y s _ hs hY => ⟨?_, ?_, ⟨mapsOnClasses s⟩, ⟨injectiveOnClasses s⟩⟩, by decide,
    Setoid.ker (fun x : Fin 6 => (⟨x % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)), ?_⟩
  · have : Finite (Quotient s) := Nat.finite_of_card_ne_zero (by omega)
    rw [Nat.card_congr (mapsOnClasses s), Nat.card_fun, hs, hY]
    rfl
  · have : Finite (Quotient s) := Nat.finite_of_card_ne_zero (by omega)
    have : Finite Y := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite (Quotient s)
    have := Fintype.ofFinite Y
    rw [Nat.card_congr ((injectiveOnClasses s).trans (Equiv.subtypeInjectiveEquivEmbedding _ _)),
      Nat.card_eq_fintype_card, Fintype.card_embedding_eq, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hs, hY]
    rfl
  · rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (by decide)), Nat.card_fin]

/-! ### What follows? -/

/-- The set `{1, 2, …, 8}`. -/
abbrev Eight := {n : ℕ // n ∈ Finset.Icc 1 8}

/-- The given pairs `1 ∼ 5`, `2 ∼ 6`, `8 ∼ 5` and `3 ∼ 3`. -/
def Given (x y : Eight) : Prop :=
  (x.1, y.1) ∈ ({(1, 5), (2, 6), (8, 5), (3, 3)} : Finset (ℕ × ℕ))

instance : DecidableRel Given := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

/-- One element of each class: `5` for `1` and `8`, `6` for `2`, and each other element for itself. -/
def rep (x : Eight) : Eight :=
  if x.1 = 1 ∨ x.1 = 8 then ⟨5, by decide⟩ else if x.1 = 2 then ⟨6, by decide⟩ else x

/-- The smallest equivalence relation that holds for the given pairs is "the same element `rep`". -/
theorem least_given : IsLeast Given fun x y => rep x = rep y := by
  refine ⟨⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩, by decide +kernel,
    fun T hT hR x y h => ?_⟩
  have step : ∀ x, x = rep x ∨ Given x (rep x) := by decide +kernel
  have toRep : ∀ x, T x (rep x) := fun x => (step x).elim (fun e => e ▸ hT.refl x) (hR _ _)
  exact hT.trans (toRep x) (h ▸ hT.symm (toRep y))

/-- Drill `dev.set.maps.quotient.what-a-map-forgets/hang-together`. There is exactly one smallest
equivalence relation on `{1, …, 8}` with the given pairs. It has `5` classes, the class of `1` has `3`
elements, and it holds for `16` pairs `(x, y)`. The classes are `{1, 5, 8}`, `{2, 6}`, `{3}`, `{4}`,
`{7}`, and a set with `k` elements contains `k²` pairs. -/
theorem hang_together :
    (∃! S, IsLeast Given S) ∧
    ∀ (S : Eight → Eight → Prop) (h : IsLeast Given S),
      Nat.card (Quotient ⟨S, h.1⟩) = 5 ∧
      {y | S ⟨1, by decide⟩ y}.ncard = 3 ∧
      {p : Eight × Eight | S p.1 p.2}.ncard = 16 ∧
      (∀ x y, S x y ↔ ∃ B ∈ ({{1, 5, 8}, {2, 6}, {3}, {4}, {7}} : Finset (Finset ℕ)),
        x.1 ∈ B ∧ y.1 ∈ B) ∧
      (∀ C : Set Eight, {p : Eight × Eight | p.1 ∈ C ∧ p.2 ∈ C}.ncard = C.ncard ^ 2) ∧
      3 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 = 16 := by
  have U := (generated_by_zigzags Given).1
  refine ⟨U, fun S h => ?_⟩
  obtain rfl := U.unique h least_given
  refine ⟨?_, ?_, ?_, by decide +kernel, fun C => ?_, by decide⟩
  · change Nat.card (Quotient (Setoid.ker rep)) = 5
    rw [Nat.card_congr (Setoid.quotientKerEquivRange rep), Nat.card_eq_fintype_card]
    decide +kernel
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    decide +kernel
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    decide +kernel
  · rw [show {p : Eight × Eight | p.1 ∈ C ∧ p.2 ∈ C} = C ×ˢ C from rfl, Set.ncard_prod, sq]

/-- The given pairs of the last drill: `n ∼ n + a` and `n ∼ n + b` for every integer `n`. -/
def Steps (a b : ℤ) (x y : ℤ) : Prop := y = x + a ∨ y = x + b

/-- "The difference is a multiple of `d`" is an equivalence relation on the integers. -/
theorem multiple_equivalence (d : ℕ) : Equivalence fun x y : ℤ => (d : ℤ) ∣ x - y :=
  ⟨fun x => by simp, fun {x y} h => by simpa using dvd_neg.mpr h,
    fun {x y z} h k => by simpa using dvd_add h k⟩

/-- The classes of "the difference is a multiple of `d`" correspond to the elements of `ZMod d`. -/
theorem multiple_classes (d : ℕ) (h : Equivalence fun x y : ℤ => (d : ℤ) ∣ x - y) :
    Nonempty (Quotient ⟨_, h⟩ ≃ ZMod d) := by
  have e : (⟨_, h⟩ : Setoid ℤ) = Setoid.ker (fun x : ℤ => (x : ZMod d)) := Setoid.ext fun x y => by
    change (d : ℤ) ∣ x - y ↔ (x : ZMod d) = y
    rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [e]
  exact ⟨Setoid.quotientKerEquivOfSurjective _ ZMod.intCast_surjective⟩

/-- What follows from the steps `a` and `b` is that the difference is a multiple of the greatest common
divisor. -/
theorem least_steps (a b : ℤ) : IsLeast (Steps a b) fun x y => (Int.gcd a b : ℤ) ∣ x - y := by
  refine ⟨multiple_equivalence _, ?_, fun T hT hR x y h => ?_⟩
  · rintro x y (rfl | rfl)
    · simpa using Int.gcd_dvd_left a b
    · simpa using Int.gcd_dvd_right a b
  · -- a step that is allowed from everywhere may be repeated, forwards and backwards
    have rep : ∀ c : ℤ, (∀ n, T n (n + c)) → ∀ k n : ℤ, T n (n + c * k) := by
      intro c hc k
      induction k using Int.induction_on with
      | zero => intro n; simpa using hT.refl n
      | succ i ih =>
        intro n
        have := hT.trans (ih n) (hc _)
        rwa [show n + c * i + c = n + c * (i + 1) by ring] at this
      | pred i ih =>
        intro n
        have := hc (n + c * (-i - 1))
        rw [show n + c * (-i - 1) + c = n + c * -i by ring] at this
        exact hT.trans (ih n) (hT.symm this)
    obtain ⟨k, hk⟩ := h
    have A := rep a (fun n => hR _ _ (Or.inl rfl)) (-(Int.gcdA a b * k)) x
    have B := rep b (fun n => hR _ _ (Or.inr rfl)) (-(Int.gcdB a b * k)) (x + a * -(Int.gcdA a b * k))
    have e : x + a * -(Int.gcdA a b * k) + b * -(Int.gcdB a b * k) = y := by
      rw [Int.gcd_eq_gcd_ab a b] at hk
      linear_combination hk
    exact e ▸ hT.trans A B

/-- Drill `dev.set.maps.quotient.what-a-map-forgets/two-periods`. The smallest equivalence relation on the
integers with `n ∼ n + a` and `n ∼ n + b` for all `n` exists. It has `3` classes for `6` and `9`, `1` for
`4` and `7`, `5` for `5` and `10`. For `6` and `9` the number `n` is related exactly to the numbers
`n + 3k`, for `4` and `7` all integers are related, and `5` and `10` give the same relation as `5` alone.
If `a` and `b` are not both `0`, the number of classes is their greatest common divisor. If both are `0`,
there are infinitely many classes. -/
theorem two_periods :
    (∀ a b : ℤ, ∃! S, IsLeast (Steps a b) S) ∧
    (∀ (S : ℤ → ℤ → Prop) (h : IsLeast (Steps 6 9) S),
      Nat.card (Quotient ⟨S, h.1⟩) = 3 ∧ ∀ n m, S n m ↔ ∃ k, m = n + 3 * k) ∧
    (∀ (S : ℤ → ℤ → Prop) (h : IsLeast (Steps 4 7) S),
      Nat.card (Quotient ⟨S, h.1⟩) = 1 ∧ ∀ n m, S n m) ∧
    (∀ (S : ℤ → ℤ → Prop) (h : IsLeast (Steps 5 10) S),
      Nat.card (Quotient ⟨S, h.1⟩) = 5 ∧ IsLeast (fun x y => y = x + 5) S) ∧
    (∀ (a b : ℤ) (S : ℤ → ℤ → Prop) (h : IsLeast (Steps a b) S), ¬ (a = 0 ∧ b = 0) →
      Nat.card (Quotient ⟨S, h.1⟩) = Int.gcd a b) ∧
    ∀ (S : ℤ → ℤ → Prop) (h : IsLeast (Steps 0 0) S), Infinite (Quotient ⟨S, h.1⟩) := by
  have U := fun a b => (generated_by_zigzags (Steps a b)).1
  have gen : ∀ (a b : ℤ) (S : ℤ → ℤ → Prop) (h : IsLeast (Steps a b) S), ¬ (a = 0 ∧ b = 0) →
      Nat.card (Quotient ⟨S, h.1⟩) = Int.gcd a b := by
    intro a b S h _
    obtain rfl := (U a b).unique h (least_steps a b)
    obtain ⟨e⟩ := multiple_classes _ h.1
    rw [Nat.card_congr e, Nat.card_zmod]
  refine ⟨U, fun S h => ⟨gen 6 9 S h (by decide), fun n m => ?_⟩,
    fun S h => ⟨gen 4 7 S h (by decide), fun n m => ?_⟩,
    fun S h => ⟨gen 5 10 S h (by decide), h.1, fun x y e => h.2.1 x y (Or.inl e),
      fun T hT hR => h.2.2 T hT ?_⟩, gen, fun S h => ?_⟩
  · obtain rfl := (U 6 9).unique h (least_steps 6 9)
    change (3 : ℤ) ∣ n - m ↔ _
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by omega⟩, fun ⟨k, hk⟩ => ⟨-k, by omega⟩⟩
  · obtain rfl := (U 4 7).unique h (least_steps 4 7)
    exact one_dvd (n - m)
  · rintro x y (e | e)
    · exact hR x y e
    · exact hT.trans (hR x (x + 5) rfl) (hR _ _ (by omega))
  · obtain rfl := (U 0 0).unique h (least_steps 0 0)
    refine Infinite.of_injective (fun n : ℤ => Quotient.mk _ n) fun x y e => ?_
    have d : (0 : ℤ) ∣ x - y := Quotient.exact e
    exact sub_eq_zero.mp (zero_dvd_iff.mp d)

end Arche.Drills.Items.WhatAMapForgets
