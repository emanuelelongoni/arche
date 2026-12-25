import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
Certificates for the drills of
`library/drills/dev.set.maps.there-and-back.questions-at-a-distance.yaml`.

Mathlib writes `f '' A` for the image of `A` and `f ⁻¹' B` for the preimage of `B`. The complement of
`B` in the whole set is `Bᶜ`, and `S.ncard` is the number of elements of a finite set `S`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.QuestionsAtADistance

open Function

/-! ### Carry sets both ways -/

/-- The numbers from `1` to `12`. -/
abbrev Twelve := {n : ℕ // n ∈ Finset.Icc 1 12}

/-- The remainder on division by `5`, as a map from the numbers `1` to `12` to `{0, 1, 2, 3, 4}`. -/
def rem (n : Twelve) : Fin 5 := ⟨n.1 % 5, Nat.mod_lt _ (by decide)⟩

/-- Drill `dev.set.maps.there-and-back.questions-at-a-distance/digits-both-ways`. The four sets have
`1`, `2`, `6` and `5` elements. The first image is `{0}`, the preimage of `{0}` consists of `5` and `10`,
that of `{1}` of `1, 6, 11`, and that of `{2}` of `2, 7, 12`. The numbers from `1` to `6` have the
remainders `1, 2, 3, 4, 0, 1`. -/
theorem digits_both_ways :
    ((rem '' {n | n.1 = 5 ∨ n.1 = 10}).ncard = 1 ∧ (rem ⁻¹' {0}).ncard = 2 ∧
      (rem ⁻¹' {1, 2}).ncard = 6 ∧ (rem '' {n | 1 ≤ n.1 ∧ n.1 ≤ 6}).ncard = 5) ∧
    rem '' {n | n.1 = 5 ∨ n.1 = 10} = {0} ∧
    (∀ n, n ∈ rem ⁻¹' {0} ↔ n.1 = 5 ∨ n.1 = 10) ∧
    (∀ n, n ∈ rem ⁻¹' {1} ↔ n.1 = 1 ∨ n.1 = 6 ∨ n.1 = 11) ∧
    (∀ n, n ∈ rem ⁻¹' {2} ↔ n.1 = 2 ∨ n.1 = 7 ∨ n.1 = 12) ∧
    (List.range' 1 6).map (fun n => n % 5) = [1, 2, 3, 4, 0, 1] := by
  have im : rem '' {n | n.1 = 5 ∨ n.1 = 10} = {0} := by
    ext y
    change (∃ n : Twelve, (n.1 = 5 ∨ n.1 = 10) ∧ rem n = y) ↔ y = 0
    revert y
    decide
  have all : rem '' {n | 1 ≤ n.1 ∧ n.1 ≤ 6} = Set.univ := by
    ext y
    change (∃ n : Twelve, (1 ≤ n.1 ∧ n.1 ≤ 6) ∧ rem n = y) ↔ True
    revert y
    decide
  have pre (B : Finset (Fin 5)) :
      (rem ⁻¹' (B : Set (Fin 5))).ncard = (Finset.univ.filter fun n => rem n ∈ B).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp
  refine ⟨⟨by rw [im, Set.ncard_singleton], ?_, ?_, by rw [all, Set.ncard_univ]; simp⟩, im,
    ?_, ?_, ?_, by decide⟩
  · have h := pre {0}
    rw [Finset.coe_singleton] at h
    rw [h]; decide
  · have h := pre {1, 2}
    rw [Finset.coe_pair] at h
    rw [h]; decide
  · change ∀ n : Twelve, rem n = 0 ↔ _
    decide
  · change ∀ n : Twelve, rem n = 1 ↔ _
    decide
  · change ∀ n : Twelve, rem n = 2 ↔ _
    decide

/-- No integer has the square `2` or `3`. -/
theorem no_square (n : ℤ) : n ^ 2 ≠ 2 ∧ n ^ 2 ≠ 3 := by
  constructor <;> intro h
  all_goals
    have h1 : n < 2 := by nlinarith
    have h2 : -2 < n := by nlinarith
    interval_cases n <;> omega

/-- The preimage of `{2, 3}` under squaring the integers is empty. -/
theorem preimage_two_three : (fun n : ℤ => n ^ 2) ⁻¹' {2, 3} = ∅ := by
  ext n
  have h := no_square n
  simp [h.1, h.2]

/-- Drill `dev.set.maps.there-and-back.questions-at-a-distance/empty-preimage`. For every map, the
preimage of `B` is empty exactly if no element of `B` is a value. It does not follow that `B` is empty or
that the source is empty: under squaring the integers the preimage of `{2, 3}` is empty. This is a map,
so the last option does not follow either. -/
theorem empty_preimage :
    (∀ (X Y : Type*) (f : X → Y) (B : Set Y), f ⁻¹' B = ∅ ↔ ∀ y ∈ B, ¬ ∃ x, f x = y) ∧
    (¬ ∀ (X Y : Type) (f : X → Y) (B : Set Y), f ⁻¹' B = ∅ → B = ∅) ∧
    (¬ ∀ (X Y : Type) (f : X → Y) (B : Set Y), f ⁻¹' B = ∅ → IsEmpty X) ∧
    (fun n : ℤ => n ^ 2) ⁻¹' {2, 3} = ∅ := by
  refine ⟨fun X Y f B => ?_, fun H => ?_, fun H => ?_, preimage_two_three⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    constructor
    · rintro h _ hy ⟨x, rfl⟩
      exact h x hy
    · exact fun h x hx => h _ hx ⟨x, rfl⟩
  · exact (Set.insert_nonempty _ _).ne_empty (H _ _ _ _ preimage_two_three)
  · exact (H _ _ _ _ preimage_two_three).false 0

/-! ### What can be asked at the other end? -/

/-- The question `Q` about an integer `n` can be answered, whatever `n` is, by somebody who is told only
`n ^ 2`: some rule gives the right answer from the square. -/
def Answerable (Q : ℤ → Prop) : Prop := ∃ rule : ℤ → Prop, ∀ n, rule (n ^ 2) ↔ Q n

/-- Drill `dev.set.maps.there-and-back.questions-at-a-distance/which-questions`. The first, third and
fourth question can be answered from `n ^ 2`, and the second cannot. An answerable question has the same
answer for `n` and `-n`. The rules are: is the square greater than `25`, is it even, is it `0`? The
numbers `3` and `-3` have the same square, and only `3` is positive. -/
theorem which_questions :
    (Answerable (fun n => n > 5 ∨ n < -5) ∧ ¬ Answerable (fun n => n > 0) ∧
      Answerable (fun n => Even n) ∧ Answerable (fun n => n = 0)) ∧
    (∀ Q, Answerable Q → ∀ n, Q n ↔ Q (-n)) ∧
    (∀ n : ℤ, (n ^ 2 > 25 ↔ n > 5 ∨ n < -5) ∧ (Even (n ^ 2) ↔ Even n) ∧ (n ^ 2 = 0 ↔ n = 0)) ∧
    ((3 : ℤ) ^ 2 = (-3) ^ 2 ∧ (3 : ℤ) > 0 ∧ ¬ (-3 : ℤ) > 0) := by
  have same : ∀ Q, Answerable Q → ∀ n, Q n ↔ Q (-n) := by
    rintro Q ⟨rule, h⟩ n
    rw [← h n, ← h (-n), neg_sq]
  have rules : ∀ n : ℤ,
      (n ^ 2 > 25 ↔ n > 5 ∨ n < -5) ∧ (Even (n ^ 2) ↔ Even n) ∧ (n ^ 2 = 0 ↔ n = 0) := by
    refine fun n => ⟨⟨fun h => ?_, ?_⟩, Int.even_pow' two_ne_zero, sq_eq_zero_iff⟩
    · by_contra hn
      push Not at hn
      nlinarith [hn.1, hn.2]
    · rintro (h | h) <;> nlinarith
  refine ⟨⟨⟨_, fun n => (rules n).1⟩, fun h => ?_, ⟨_, fun n => (rules n).2.1⟩,
    ⟨fun m => m = 0, fun n => (rules n).2.2⟩⟩, same, rules, by norm_num⟩
  exact absurd ((same _ h 3).1 (by norm_num)) (by norm_num)

/-- A set with `n` elements, `n ≠ 0`, has `2 ^ n` subsets. -/
theorem card_sets (Z : Type*) (n : ℕ) (hn : n ≠ 0) (h : Nat.card Z = n) :
    Nat.card (Set Z) = 2 ^ n := by
  classical
  have := Nat.finite_of_card_ne_zero (h ▸ hn)
  have := Fintype.ofFinite Z
  rw [← h]
  simp only [Nat.card_eq_fintype_card, Fintype.card_set]

/-- Drill `dev.set.maps.there-and-back.questions-at-a-distance/count-questions`. If `X` has `6` elements
and `f : X → Y` takes exactly `3` values, then `X` has `64` subsets, and `8` of them are preimages. The
set `Y` may be infinite. For every map, two sets have the same preimage exactly if they contain the same
values of `f`, so different sets of values have different preimages. There is such a map. -/
theorem count_questions :
    (∀ (X Y : Type*) (f : X → Y), Nat.card X = 6 → (Set.range f).ncard = 3 →
      Nat.card (Set X) = 64 ∧ {A : Set X | ∃ B : Set Y, A = f ⁻¹' B}.ncard = 8) ∧
    (∀ (X Y : Type*) (f : X → Y) (B B' : Set Y),
      f ⁻¹' B = f ⁻¹' B' ↔ B ∩ Set.range f = B' ∩ Set.range f) ∧
    ∃ f : Fin 6 → Fin 3, (Set.range f).ncard = 3 := by
  refine ⟨fun X Y f hX hf => ⟨card_sets X 6 (by decide) hX, ?_⟩, fun X Y f B B' => ?_, ?_⟩
  · have e : {A : Set X | ∃ B : Set Y, A = f ⁻¹' B} =
        (fun S : Set (Set.range f) => Set.rangeFactorization f ⁻¹' S) '' Set.univ := by
      ext A
      constructor
      · rintro ⟨B, rfl⟩
        exact ⟨Subtype.val ⁻¹' B, trivial, rfl⟩
      · rintro ⟨S, -, rfl⟩
        refine ⟨Subtype.val '' S, ?_⟩
        ext x
        constructor
        · exact fun h => ⟨_, h, rfl⟩
        · rintro ⟨y, hy, h⟩
          have h' : y = Set.rangeFactorization f x := Subtype.ext h
          subst h'
          exact hy
    rw [e, Set.ncard_image_of_injective _
      (Set.rangeFactorization_surjective (f := f)).preimage_injective, Set.ncard_univ,
      card_sets (Set.range f) 3 (by decide) hf]
    rfl
  · constructor
    · intro h
      ext y
      constructor <;> rintro ⟨hy, x, rfl⟩
      · exact ⟨(Set.ext_iff.1 h x).1 hy, x, rfl⟩
      · exact ⟨(Set.ext_iff.1 h x).2 hy, x, rfl⟩
    · intro h
      ext x
      constructor <;> intro hx
      · exact ((Set.ext_iff.1 h (f x)).1 ⟨hx, x, rfl⟩).1
      · exact ((Set.ext_iff.1 h (f x)).2 ⟨hx, x, rfl⟩).1
  · refine ⟨fun i => ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
    have h : Surjective fun i : Fin 6 => (⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) := by
      decide
    rw [h.range_eq, Set.ncard_univ]
    simp

/-! ### Safe or not? -/

/-- Drill `dev.set.maps.there-and-back.questions-at-a-distance/which-laws`. Preimages respect
differences, for every map. What lies in `f(A)` and not in `f(A')` comes from a point of `A` outside `A'`.
Images do not respect differences, and `f(A) ⊆ f(A')` does not give `A ⊆ A'`. The example is the constant
map with the value `0` on `{1, 2}`. (The type `Bool` with its elements `false` and `true` stands for
`{1, 2}`.) -/
theorem which_laws :
    (∀ (X Y : Type*) (f : X → Y) (B B' : Set Y), f ⁻¹' (B \ B') = f ⁻¹' B \ f ⁻¹' B') ∧
    (∀ (X Y : Type*) (f : X → Y) (A A' : Set X), f '' A \ f '' A' ⊆ f '' (A \ A')) ∧
    (¬ ∀ (X Y : Type) (f : X → Y) (A A' : Set X), f '' (A \ A') = f '' A \ f '' A') ∧
    (¬ ∀ (X Y : Type) (f : X → Y) (A A' : Set X), f '' A ⊆ f '' A' → A ⊆ A') ∧
    (let f : Bool → ℕ := fun _ => 0
     f '' ({false, true} \ {true}) = {0} ∧ f '' {false, true} \ f '' {true} = ∅ ∧
      ¬ ({false} : Set Bool) ⊆ {true} ∧ f '' {false} = f '' {true}) := by
  have ex : let f : Bool → ℕ := fun _ => 0
      f '' ({false, true} \ {true}) = {0} ∧ f '' {false, true} \ f '' {true} = ∅ ∧
      ¬ ({false} : Set Bool) ⊆ {true} ∧ f '' {false} = f '' {true} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext y; simp
    · ext y; simp
    · simp
    · ext y; simp
  refine ⟨fun X Y f B B' => rfl, fun X Y f A A' => Set.subset_image_sdiff f A A', fun H => ?_,
    fun H => ?_, ex⟩
  · have h := H Bool ℕ (fun _ => 0) {false, true} {true}
    rw [ex.1, ex.2.1] at h
    exact (Set.singleton_nonempty _).ne_empty h
  · have h := H Bool ℕ (fun _ => 0) {false} {true} ex.2.2.2.subset
    simpa using h (Set.mem_singleton false)

/-- Drill `dev.set.maps.there-and-back.questions-at-a-distance/one-search-or-two`. The second line
follows from the first, for every map. The third does not follow from the second. The fourth would follow
from the third. The claim itself is false. The third line follows from the second, for all `A`, `A'`,
`a` and `a'`, exactly if `f` is injective, and then `a = a'`. -/
theorem one_search_or_two :
    (∀ (X Y : Type*) (f : X → Y) (A A' : Set X) (y : Y), y ∈ f '' A → y ∈ f '' A' →
      (∃ a ∈ A, y = f a) ∧ ∃ a' ∈ A', y = f a') ∧
    (¬ ∀ (X Y : Type) (f : X → Y) (A A' : Set X) (y : Y) (a a' : X),
      a ∈ A → y = f a → a' ∈ A' → y = f a' → a ∈ A ∩ A') ∧
    (∀ (X Y : Type*) (f : X → Y) (A A' : Set X) (y : Y) (a : X),
      y = f a → a ∈ A ∩ A' → y ∈ f '' (A ∩ A')) ∧
    (¬ ∀ (X Y : Type) (f : X → Y) (A A' : Set X), f '' A ∩ f '' A' ⊆ f '' (A ∩ A')) ∧
    (∀ (X Y : Type*) (f : X → Y),
      (∀ (A A' : Set X) (y : Y) (a a' : X),
        a ∈ A → y = f a → a' ∈ A' → y = f a' → a ∈ A ∩ A') ↔ Injective f) ∧
    ∀ (X Y : Type*) (f : X → Y), Injective f → ∀ a a', f a = f a' → a = a' := by
  refine ⟨?_, fun H => ?_, ?_, fun H => ?_, fun X Y f => ⟨fun H x x' h => ?_, ?_⟩,
    fun X Y f hf a a' h => hf h⟩
  · rintro X Y f A A' y ⟨a, ha, h⟩ ⟨a', ha', h'⟩
    exact ⟨⟨a, ha, h.symm⟩, a', ha', h'.symm⟩
  · have h := H Bool ℕ (fun _ => 0) {false} {true} 0 false true rfl rfl rfl rfl
    exact Bool.false_ne_true h.2
  · rintro X Y f A A' y a rfl ha
    exact ⟨a, ha, rfl⟩
  · obtain ⟨a, ⟨h1, h2⟩, -⟩ := H Bool ℕ (fun _ => 0) {false} {true}
      ⟨⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩
    exact Bool.false_ne_true (h1.symm.trans h2)
  · exact (H {x} {x'} (f x) x x' rfl rfl rfl h).2
  · intro hf A A' y a a' ha h ha' h'
    obtain rfl := hf (h.symm.trans h')
    exact ⟨ha, ha'⟩

/-! ### Round trips -/

/-- Squaring, as a map from the integers to the integers. -/
def sq (n : ℤ) : ℤ := n ^ 2

/-- Drill `dev.set.maps.there-and-back.questions-at-a-distance/return-tickets`. The four sets have `4`,
`1`, `3` and `0` elements. The image of `{1, 2}` is `{1, 4}`, and the sets themselves are
`{-2, -1, 1, 2}`, `{0}`, `{0, 1, 4}` and the empty set. -/
theorem return_tickets :
    ((sq ⁻¹' (sq '' {1, 2})).ncard = 4 ∧ (sq ⁻¹' (sq '' {0})).ncard = 1 ∧
      (sq '' (sq ⁻¹' {0, 1, 2, 3, 4})).ncard = 3 ∧ (sq '' (sq ⁻¹' {2, 3})).ncard = 0) ∧
    sq '' {1, 2} = {1, 4} ∧ sq ⁻¹' (sq '' {1, 2}) = {-2, -1, 1, 2} ∧ sq ⁻¹' (sq '' {0}) = {0} ∧
    sq '' (sq ⁻¹' {0, 1, 2, 3, 4}) = {0, 1, 4} ∧ sq '' (sq ⁻¹' {2, 3}) = ∅ := by
  have one (n : ℤ) : n ^ 2 = 1 ↔ n = 1 ∨ n = -1 := by
    rw [show (1 : ℤ) = 1 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]; norm_num
  have four (n : ℤ) : n ^ 2 = 4 ↔ n = 2 ∨ n = -2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
  have i : sq '' {1, 2} = {1, 4} := by
    rw [Set.image_pair]; norm_num [sq]
  have a : sq ⁻¹' (sq '' {1, 2}) = {-2, -1, 1, 2} := by
    rw [i]
    ext n
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, sq, one, four]
    tauto
  have b : sq ⁻¹' (sq '' {0}) = {0} := by
    ext n
    simp [sq]
  have c : sq '' (sq ⁻¹' {0, 1, 2, 3, 4}) = {0, 1, 4} := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, sq]
    constructor
    · rintro ⟨n, h, rfl⟩
      have := no_square n
      tauto
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩]
  have d : sq '' (sq ⁻¹' {2, 3}) = ∅ := by
    rw [show sq ⁻¹' {2, 3} = ∅ from preimage_two_three, Set.image_empty]
  refine ⟨⟨?_, by rw [b, Set.ncard_singleton], ?_, by rw [d, Set.ncard_empty]⟩, i, a, b, c, d⟩
  · rw [a, show ({-2, -1, 1, 2} : Set ℤ) = (({-2, -1, 1, 2} : Finset ℤ) : Set ℤ) by simp,
      Set.ncard_coe_finset]
    rfl
  · rw [c, show ({0, 1, 4} : Set ℤ) = (({0, 1, 4} : Finset ℤ) : Set ℤ) by simp,
      Set.ncard_coe_finset]
    rfl

/-- Drill `dev.set.maps.there-and-back.questions-at-a-distance/change-sides`. For every map `f`, that
`f(A)` and `B` have no common element says `f a ∉ B` for all `a ∈ A`, and it is equivalent to the first
and to the third option. The second option implies it and does not follow from it. The last option can
only be compared if `X` and `Y` have elements in common; already for maps from a set to itself neither
of the two statements implies the other. -/
theorem change_sides :
    (∀ (X Y : Type*) (f : X → Y) (A : Set X) (B : Set Y),
      (f '' A ∩ B = ∅ ↔ ∀ a ∈ A, f a ∉ B) ∧
      (f '' A ∩ B = ∅ ↔ A ∩ f ⁻¹' B = ∅) ∧
      (f '' A ∩ B = ∅ ↔ A ⊆ f ⁻¹' Bᶜ) ∧
      (f ⁻¹' B = ∅ → f '' A ∩ B = ∅)) ∧
    (¬ ∀ (X Y : Type) (f : X → Y) (A : Set X) (B : Set Y), f '' A ∩ B = ∅ → f ⁻¹' B = ∅) ∧
    (¬ ∀ (X : Type) (f : X → X) (A B : Set X), f '' A ∩ B = ∅ → A ∩ B = ∅) ∧
    (¬ ∀ (X : Type) (f : X → X) (A B : Set X), A ∩ B = ∅ → f '' A ∩ B = ∅) := by
  have pts (X Y : Type _) (f : X → Y) (A : Set X) (B : Set Y) :
      f '' A ∩ B = ∅ ↔ ∀ a ∈ A, f a ∉ B := by
    rw [Set.eq_empty_iff_forall_notMem]
    constructor
    · exact fun h a ha hb => h (f a) ⟨⟨a, ha, rfl⟩, hb⟩
    · rintro h _ ⟨⟨a, ha, rfl⟩, hb⟩
      exact h a ha hb
  refine ⟨fun X Y f A B => ⟨pts X Y f A B, ?_, pts X Y f A B, fun h => ?_⟩, fun H => ?_,
    fun H => ?_, fun H => ?_⟩
  · rw [pts, Set.eq_empty_iff_forall_notMem]
    exact ⟨fun h a ha => h a ha.1 ha.2, fun h a ha hb => h a ⟨ha, hb⟩⟩
  · rw [pts]
    exact fun a _ hb => (h ▸ (show a ∈ f ⁻¹' B from hb) : a ∈ (∅ : Set X))
  · have h := H Bool Bool id ∅ {true} (by simp)
    exact (Set.singleton_nonempty _).ne_empty h
  · have h := H Bool not {true} {true} (by simp)
    simp at h
  · have h := H Bool not {false} {true} (by simp)
    simp at h

end Arche.Drills.Items.QuestionsAtADistance
