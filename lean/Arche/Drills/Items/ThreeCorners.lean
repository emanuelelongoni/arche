import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ThreeCorners

/-!
Certificates for the drills of `library/drills/dev.alg.structures.two-factors.three-corners.yaml`.

The hours are the natural numbers below `12`. Two equivalence relations `α` and `β` on a set make a
table: its rows are the classes of `α`, its columns the classes of `β`, and an element stands in the
row and the column of its two classes.
-/

universe u

/-! ### A place for each pair -/

/-- The place of the hour `h`: the remainders on division by `m` (row) and by `n` (column). -/
def place (m n h : ℕ) : ℕ × ℕ := (h % m, h % n)

/-- All places of the table: `m` rows and `n` columns. -/
def places (m n : ℕ) : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range n

/-- The hours that stand in the place `p`. -/
def hoursAt (m n : ℕ) (p : ℕ × ℕ) : Finset ℕ := (Finset.range 12).filter fun h => place m n h = p

/-- The places that are taken by an hour. -/
def taken (m n : ℕ) : Finset (ℕ × ℕ) := (Finset.range 12).image (place m n)

/-- Each place holds exactly one hour. -/
def OneEach (m n : ℕ) : Prop := ∀ p ∈ places m n, ∃! h, h < 12 ∧ place m n h = p

lemma oneEach_iff (m n : ℕ) : OneEach m n ↔ ∀ p ∈ places m n, (hoursAt m n p).card = 1 := by
  refine forall₂_congr fun p _ => ?_
  rw [Finset.card_eq_one, Finset.singleton_iff_unique_mem]
  simp [hoursAt]

/-- Drill `dev.alg.structures.two-factors.three-corners/which-pairs-of-remainders`. Each place holds
exactly one hour for `3, 4` (option 0) and for `12, 1` (option 2), and not for `2, 6`, for `4, 6` and
for `2, 3`. Whole numbers with the same remainders on division by `3` and by `4` differ by a multiple
of `12`, and the twelve hours take all twelve places. For `12, 1` there is one column. For `2, 6` there
are twelve places too, but `0` and `6` stand together. For `4, 6` there are `24` places, and twelve
stay empty. For `2, 3` there are six places, and each holds two hours. -/
theorem which_pairs_of_remainders :
    (OneEach 3 4 ∧ ¬ OneEach 2 6 ∧ OneEach 12 1 ∧ ¬ OneEach 4 6 ∧ ¬ OneEach 2 3) ∧
    ((∀ x y : ℤ, x % 3 = y % 3 → x % 4 = y % 4 → 12 ∣ x - y) ∧ (taken 3 4).card = 12 ∧
      (places 3 4).card = 12) ∧
    ((∀ p ∈ places 12 1, p.2 = 0) ∧ ∀ r < 12, hoursAt 12 1 (r, 0) = {r}) ∧
    ((places 2 6).card = 12 ∧ place 2 6 0 = place 2 6 6) ∧
    ((places 4 6).card = 24 ∧ (places 4 6 \ taken 4 6).card = 12) ∧
    ((places 2 3).card = 6 ∧ ∀ p ∈ places 2 3, (hoursAt 2 3 p).card = 2) := by
  simp only [oneEach_iff]
  refine ⟨by decide, ⟨fun x y h k => by omega, by decide, by decide⟩, by decide, by decide,
    by decide, by decide⟩

/-- Drill `dev.alg.structures.two-factors.three-corners/four-and-six`. There are `24` places, `12` are
taken, and in the row of the remainder `2` there are `3` empty places. Whole numbers in the same place
differ by a multiple of `4` and of `6`, so of `12`, and two hours in the same place are equal. An hour
with the remainder `2` on division by `4` is even. In this row the columns `1, 3, 5` are empty, and
`0`, `2`, `4` hold just the hours `6`, `2` and `10`. -/
theorem four_and_six :
    ((places 4 6).card = 24 ∧ (taken 4 6).card = 12 ∧
      ((places 4 6 \ taken 4 6).filter fun p => p.1 = 2).card = 3) ∧
    (∀ x y : ℤ, x % 4 = y % 4 → x % 6 = y % 6 → 4 ∣ x - y ∧ 6 ∣ x - y ∧ 12 ∣ x - y) ∧
    (∀ h < 12, ∀ k < 12, place 4 6 h = place 4 6 k → h = k) ∧
    (∀ h : ℕ, h % 4 = 2 → Even h) ∧
    ((places 4 6 \ taken 4 6).filter fun p => p.1 = 2) = {(2, 1), (2, 3), (2, 5)} ∧
    hoursAt 4 6 (2, 0) = {6} ∧ hoursAt 4 6 (2, 2) = {2} ∧ hoursAt 4 6 (2, 4) = {10} := by
  refine ⟨by decide, fun x y h k => by omega, by decide, fun h e => ?_, by decide, by decide,
    by decide, by decide⟩
  rw [Nat.even_iff]
  omega

/-! ### The element at a given place -/

/-- Drill `dev.alg.structures.two-factors.three-corners/same-as-two-others`. The hour `2` is the only
one with the remainder of `6` on division by `4` and of `5` on division by `3`; for `5` and `6` it is
`9`, and for `4` and `2` it is `8`. Then the hours in the three rows. For any two numbers there is
exactly one such hour. -/
theorem same_as_two_others :
    ((∀ h < 12, h % 4 = 6 % 4 ∧ h % 3 = 5 % 3 ↔ h = 2) ∧
      (∀ h < 12, h % 4 = 5 % 4 ∧ h % 3 = 6 % 3 ↔ h = 9) ∧
      ∀ h < 12, h % 4 = 4 % 4 ∧ h % 3 = 2 % 3 ↔ h = 8) ∧
    ((∀ h < 12, h % 4 = 6 % 4 ↔ h = 2 ∨ h = 6 ∨ h = 10) ∧
      (∀ h < 12, h % 4 = 5 % 4 ↔ h = 1 ∨ h = 5 ∨ h = 9) ∧ 3 ∣ 6 ∧
      (∀ h < 12, h % 4 = 4 % 4 ↔ h = 0 ∨ h = 4 ∨ h = 8)) ∧
    ∀ a c : ℕ, ∃! h, h < 12 ∧ h % 4 = a % 4 ∧ h % 3 = c % 3 := by
  refine ⟨by decide, by decide, fun a c => ⟨(9 * a + 4 * c) % 12, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · omega
  · omega
  · omega
  · rintro h ⟨h1, h2, h3⟩
    omega

/-- Drill `dev.alg.structures.two-factors.three-corners/sum-and-difference`. The point `(4, 2)` is the
only one with the sum `5 + 1 = 6` and the difference `7 - 5 = 2`, and the two conditions give `2x = 8`.
There is exactly one real point for any sum `s` and any difference `d`, so for any two points exactly
one is related by `α` to the first and by `β` to the second. No point with whole coordinates has the
sum `1` and the difference `0`, although `(1, 0)` has this sum and `(0, 0)` this difference; the real
point with these is `(1/2, 1/2)`. -/
theorem sum_and_difference :
    (∀ x y : ℝ, x + y = 5 + 1 ∧ x - y = 7 - 5 ↔ x = 4 ∧ y = 2) ∧
    (∀ x y : ℝ, x + y = 6 → x - y = 2 → 2 * x = 8) ∧
    (∀ s d : ℝ, ∃! p : ℝ × ℝ, p.1 + p.2 = s ∧ p.1 - p.2 = d) ∧
    (∀ a c : ℝ × ℝ, ∃! p : ℝ × ℝ, p.1 + p.2 = a.1 + a.2 ∧ p.1 - p.2 = c.1 - c.2) ∧
    ((¬ ∃ x y : ℤ, x + y = 1 ∧ x - y = 0) ∧ (1 + 0 : ℤ) = 1 ∧ (0 - 0 : ℤ) = 0 ∧
      ∀ x y : ℝ, x + y = 1 ∧ x - y = 0 ↔ x = 1 / 2 ∧ y = 1 / 2) := by
  have one (s d : ℝ) : ∃! p : ℝ × ℝ, p.1 + p.2 = s ∧ p.1 - p.2 = d := by
    refine ⟨((s + d) / 2, (s - d) / 2), ⟨by ring, by ring⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨h, k⟩
    simp only at h k
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  refine ⟨fun x y => ⟨fun h => ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩, ?_⟩,
    fun x y h k => by linarith, one, fun a c => one _ _, ?_, by norm_num, by norm_num,
    fun x y => ⟨fun h => ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩
    norm_num
  · rintro ⟨x, y, h, k⟩
    omega
  · rintro ⟨rfl, rfl⟩
    norm_num

/-! ### Three corners and the fourth -/

/-- The place of `x` in the table of `α` and `β`: its row and its column. -/
def corner {X : Type u} (α β : Setoid X) (x : X) : Quotient α × Quotient β :=
  (Quotient.mk α x, Quotient.mk β x)

/-- One step: to an element of the same row or of the same column. -/
def Step {X : Type u} (α β : Setoid X) (x y : X) : Prop := α x y ∨ β x y

/-- One can go from `x` to `y` in `n` steps. -/
def Walk {X : Type u} (α β : Setoid X) : ℕ → X → X → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, Step α β x z ∧ Walk α β n z y

/-- No place is empty exactly when "row, then column" leads from everywhere to everywhere. -/
theorem corner_surjective {X : Type u} (α β : Setoid X) :
    Function.Surjective (corner α β) ↔ ∀ a c, ∃ b, α a b ∧ β b c := by
  constructor
  · intro h a c
    obtain ⟨b, hb⟩ := h (Quotient.mk α a, Quotient.mk β c)
    exact ⟨b, α.symm (Quotient.exact (congrArg Prod.fst hb)),
      Quotient.exact (congrArg Prod.snd hb)⟩
  · rintro h ⟨p, q⟩
    induction p using Quotient.inductionOn with | _ a
    induction q using Quotient.inductionOn with | _ c
    obtain ⟨b, hb, hc⟩ := h a c
    exact ⟨b, Prod.ext (Quotient.sound (α.symm hb)) (Quotient.sound hc)⟩

/-- The chain `1 < 2 < 3 < 4`. -/
abbrev Chain : Type := {n : ℕ // n ∈ Finset.Icc 1 4}

/-- The number `1` of the chain. -/
def one : Chain := ⟨1, by decide⟩
/-- The number `2` of the chain. -/
def two : Chain := ⟨2, by decide⟩
/-- The number `3` of the chain. -/
def three : Chain := ⟨3, by decide⟩
/-- The number `4` of the chain. -/
def four : Chain := ⟨4, by decide⟩

/-- The number of the class of `α` in which `x` lies: `{1, 2}` or `{3, 4}`. -/
def rowOf (x : Chain) : ℕ := if x.1 ≤ 2 then 1 else 2

/-- The number of the class of `β` in which `x` lies: `{1}`, `{2, 3}` or `{4}`. -/
def columnOf (x : Chain) : ℕ := if x.1 = 1 then 1 else if x.1 ≤ 3 then 2 else 3

/-- The relation `α`. -/
def rows : Setoid Chain := Setoid.ker rowOf
/-- The relation `β`. -/
def columns : Setoid Chain := Setoid.ker columnOf

instance : DecidableRel rows.r := fun x y => decEq (rowOf x) (rowOf y)
instance : DecidableRel columns.r := fun x y => decEq (columnOf x) (columnOf y)

instance (n : ℕ) (x y : Chain) : Decidable (Walk rows columns n x y) := by
  induction n generalizing x with
  | zero => exact decEq x y
  | succ n ih =>
    have : ∀ z, Decidable (Step rows columns x z) := fun z =>
      inferInstanceAs (Decidable (rows.r x z ∨ columns.r x z))
    exact inferInstanceAs (Decidable (∃ z, Step rows columns x z ∧ Walk rows columns n z y))

/-- Drill `dev.alg.structures.two-factors.three-corners/staircase`. First the classes of `α` and `β`.
There are `6` places, `4` of them are taken, and `3` is the least number of steps from `1` to `4`. There
are two rows and three columns, and no two elements share a place. A step from `1` leads to `2` (or
stays), a step from `2` to `1` or `3`, a step from `3` to `2` or `4`. "Row, then column" does not lead
from `4` to `1`. On any set, with any two equivalence relations, it leads everywhere exactly when no
place is empty. -/
theorem staircase :
    ((∀ x : Chain, x = one ∨ x = two ∨ x = three ∨ x = four) ∧
      (∀ x : Chain, (rows one x ↔ x = one ∨ x = two) ∧ (rows three x ↔ x = three ∨ x = four)) ∧
      ∀ x : Chain, (columns one x ↔ x = one) ∧ (columns two x ↔ x = two ∨ x = three) ∧
        (columns four x ↔ x = four)) ∧
    (Nat.card (Quotient rows × Quotient columns) = 6 ∧ (Set.range (corner rows columns)).ncard = 4 ∧
      IsLeast {n | Walk rows columns n one four} 3) ∧
    (Nat.card (Quotient rows) = 2 ∧ Nat.card (Quotient columns) = 3 ∧
      Function.Injective (corner rows columns)) ∧
    ((∀ x, Step rows columns one x ↔ x = one ∨ x = two) ∧
      (∀ x, Step rows columns two x ↔ x = two ∨ x = one ∨ x = three) ∧
      ∀ x, Step rows columns three x ↔ x = three ∨ x = two ∨ x = four) ∧
    (¬ ∃ b, rows four b ∧ columns b one) ∧
    ∀ (X : Type u) (α β : Setoid X),
      Function.Surjective (corner α β) ↔ ∀ a c, ∃ b, α a b ∧ β b c := by
  have inj : Function.Injective (corner rows columns) := fun x y h =>
    (by decide : ∀ x y : Chain, rows.r x y → columns.r x y → x = y) x y
      (Quotient.exact (congrArg Prod.fst h)) (Quotient.exact (congrArg Prod.snd h))
  have r2 : Nat.card (Quotient rows) = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c3 : Nat.card (Quotient columns) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by rw [Nat.card_prod, r2, c3], ?_, ?_, ?_⟩, ⟨r2, c3, inj⟩,
    ⟨?_, ?_, ?_⟩, ?_, fun X => corner_surjective⟩
  · exact (by decide : ∀ x : Chain,
      (rows.r one x ↔ x = one ∨ x = two) ∧ (rows.r three x ↔ x = three ∨ x = four))
  · exact (by decide : ∀ x : Chain, (columns.r one x ↔ x = one) ∧
      (columns.r two x ↔ x = two ∨ x = three) ∧ (columns.r four x ↔ x = four))
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    decide
  · exact (by decide : Walk rows columns 3 one four)
  · intro n h
    by_contra k
    exact (by decide : ∀ n < 3, ¬ Walk rows columns n one four) n (not_le.1 k) h
  · exact (by decide : ∀ x : Chain, rows.r one x ∨ columns.r one x ↔ x = one ∨ x = two)
  · exact (by decide : ∀ x : Chain,
      rows.r two x ∨ columns.r two x ↔ x = two ∨ x = one ∨ x = three)
  · exact (by decide : ∀ x : Chain,
      rows.r three x ∨ columns.r three x ↔ x = three ∨ x = two ∨ x = four)
  · exact (by decide : ¬ ∃ b : Chain, rows.r four b ∧ columns.r b one)

/-- In a group three corners give the fourth. `Con G` is the type of the equivalence relations on `G`
that respect the product. -/
theorem fourth {G : Type u} [Group G] (α β : Con G) {a b c : G} (h : α a b) (k : β b c) :
    α (a * b⁻¹ * c) c ∧ β (a * b⁻¹ * c) a := by
  constructor
  · simpa using α.mul (α.mul h (α.refl b⁻¹)) (α.refl c)
  · simpa using β.mul (β.refl (a * b⁻¹)) (β.symm k)

/-- Drill `dev.alg.structures.two-factors.three-corners/the-fourth-corner`. `Con G` is the type of the
equivalence relations on `G` that respect the product; the first line says that they respect the
inverse too. Options 0 and 1, `a b⁻¹ c` and `c b⁻¹ a`, satisfy both conditions in every group. For each
other option there are a group, relations and elements for which it does not:
for `a c b⁻¹` with equality for `α` and the full relation for `β`, for `a b c` with equality for both
and `a = b = c`, for `a⁻¹ b c` with the full relation for `α` and equality for `β`. In the first of
these cases the element must be `c`, in the last it must be `a`. -/
theorem the_fourth_corner :
    (∀ (G : Type u) [Group G] (α : Con G) (x y : G), α x y → α x⁻¹ y⁻¹) ∧
    (∀ (G : Type u) [Group G] (α β : Con G) (a b c : G), α a b → β b c →
      (α (a * b⁻¹ * c) c ∧ β (a * b⁻¹ * c) a) ∧ (α (c * b⁻¹ * a) c ∧ β (c * b⁻¹ * a) a)) ∧
    (∃ (G : Type) (_ : Group G) (α β : Con G) (a b c : G), α = ⊥ ∧ β = ⊤ ∧ α a b ∧ β b c ∧
      ¬ (α (a * c * b⁻¹) c ∧ β (a * c * b⁻¹) a)) ∧
    (∃ (G : Type) (_ : Group G) (α β : Con G) (a b c : G), α = ⊥ ∧ β = ⊥ ∧ a = b ∧ b = c ∧
      α a b ∧ β b c ∧ ¬ (α (a * b * c) c ∧ β (a * b * c) a)) ∧
    (∃ (G : Type) (_ : Group G) (α β : Con G) (a b c : G), α = ⊤ ∧ β = ⊥ ∧ α a b ∧ β b c ∧
      ¬ (α (a⁻¹ * b * c) c ∧ β (a⁻¹ * b * c) a)) ∧
    ∀ (G : Type u) [Group G] (a b c d : G),
      (((⊥ : Con G) a b → ((⊥ : Con G) d c ∧ (⊤ : Con G) d a ↔ d = c)) ∧
      ((⊥ : Con G) b c → ((⊤ : Con G) d c ∧ (⊥ : Con G) d a ↔ d = a))) := by
  have bot {G : Type u} [Group G] (x y : G) : (⊥ : Con G) x y ↔ x = y := Iff.rfl
  have top {G : Type u} [Group G] (x y : G) : (⊤ : Con G) x y := trivial
  refine ⟨fun G _ α x y h => α.inv h, fun G _ α β a b c h k => ⟨fourth α β h k, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (fourth β α (β.symm k) (α.symm h)).symm
  · refine ⟨Equiv.Perm (Fin 3), inferInstance, ⊥, ⊤, c[0, 1], c[0, 1], c[1, 2], rfl, rfl, rfl,
      trivial, fun h => ?_⟩
    exact (by decide : (c[0, 1] * c[1, 2] * c[0, 1]⁻¹ : Equiv.Perm (Fin 3)) ≠ c[1, 2]) h.1
  · refine ⟨Equiv.Perm (Fin 3), inferInstance, ⊥, ⊥, c[0, 1, 2], c[0, 1, 2], c[0, 1, 2], rfl, rfl,
      rfl, rfl, rfl, rfl, fun h => ?_⟩
    exact (by decide : (c[0, 1, 2] * c[0, 1, 2] * c[0, 1, 2] : Equiv.Perm (Fin 3)) ≠ c[0, 1, 2]) h.1
  · refine ⟨Equiv.Perm (Fin 3), inferInstance, ⊤, ⊥, c[0, 1, 2], 1, 1, rfl, rfl, trivial, rfl,
      fun h => ?_⟩
    exact (by decide : (c[0, 1, 2]⁻¹ * 1 * 1 : Equiv.Perm (Fin 3)) ≠ c[0, 1, 2]) h.2
  · exact fun G _ a b c d => ⟨fun _ => ⟨fun h => (bot _ _).1 h.1, fun h => ⟨h, top _ _⟩⟩,
      fun _ => ⟨fun h => (bot _ _).1 h.2, fun h => ⟨top _ _, h⟩⟩⟩

/-- A step of `β` followed by one of `α` can be exchanged for a step of `α` followed by one of `β`. -/
theorem exchange {G : Type u} [Group G] (α β : Con G) {a b c : G} (h : β a b) (k : α b c) :
    α a (a * b⁻¹ * c) ∧ β (a * b⁻¹ * c) c :=
  ⟨α.symm (fourth β α h k).2, (fourth β α h k).1⟩

/-- Every zigzag in a group has a short cut. -/
theorem short_cut {G : Type u} [Group G] (α β : Con G) {x y : G}
    (h : Relation.ReflTransGen (fun a b => α a b ∨ β a b) x y) : ∃ b, α x b ∧ β b y := by
  induction h with
  | refl => exact ⟨x, α.refl x, β.refl x⟩
  | tail _ s ih =>
    obtain ⟨b, hb, k⟩ := ih
    rcases s with s | s
    · obtain ⟨p, q⟩ := exchange α β k s
      exact ⟨_, α.trans hb p, q⟩
    · exact ⟨b, hb, β.trans k s⟩

/-- Drill `dev.alg.structures.two-factors.three-corners/group-of-twenty-four`. Let `α` and `β` be
equivalence relations on a group with `24` elements that respect the product (and so the inverse),
with four and with six classes, and let steps of `α` and `β` lead from every element to every other.
Then each class of `α` and each class of `β` have exactly one element in common. On the way, for every
group: a step of `β` and one of `α` can be exchanged by way of `a b⁻¹ c`; and if steps lead
everywhere, one step of `α` and one of `β` are enough, and each class of `α` meets each class of `β`.
The third part gives such relations on the group `ℤ/4 × ℤ/6`: the same first and the same second
component. The last part shows that the assumption on the steps is needed. On `ℤ/24` the relations
"same modulo `4`" and "same modulo `6`" have four and six classes, but no steps lead from `0` to `1`;
the classes of `0` and of `1` have no element in common, and the two classes of `0` have both `0` and
`12` in common. -/
theorem group_of_twenty_four :
    (∀ (G : Type u) [Group G] (α β : Con G), Nat.card G = 24 →
      Nat.card α.Quotient = 4 → Nat.card β.Quotient = 6 →
      (∀ x y, Relation.ReflTransGen (fun a b => α a b ∨ β a b) x y) →
      Nat.card (α.Quotient × β.Quotient) = 24 ∧
      ∀ (A : α.Quotient) (B : β.Quotient), ∃! x : G, (x : α.Quotient) = A ∧ (x : β.Quotient) = B) ∧
    (∀ (G : Type u) [Group G] (α β : Con G),
      (∀ x y, α x y → α x⁻¹ y⁻¹) ∧
      (∀ a b c, β a b → α b c → α a (a * b⁻¹ * c) ∧ β (a * b⁻¹ * c) c) ∧
      ((∀ x y, Relation.ReflTransGen (fun a b => α a b ∨ β a b) x y) →
        (∀ x y, ∃ b, α x b ∧ β b y) ∧
        ∀ (A : α.Quotient) (B : β.Quotient), ∃ x : G,
          (x : α.Quotient) = A ∧ (x : β.Quotient) = B)) ∧
    (∃ α β : Con (Multiplicative (ZMod 4) × Multiplicative (ZMod 6)),
      (∀ x y, (α x y ↔ x.1 = y.1) ∧ (β x y ↔ x.2 = y.2)) ∧
      Nat.card (Multiplicative (ZMod 4) × Multiplicative (ZMod 6)) = 24 ∧
      Nat.card α.Quotient = 4 ∧ Nat.card β.Quotient = 6 ∧
      ∀ x y, Relation.ReflTransGen (fun a b => α a b ∨ β a b) x y) ∧
    ∃ α β : Con (Multiplicative (ZMod 24)),
      (∀ k l : ℤ, (α (.ofAdd (k : ZMod 24)) (.ofAdd (l : ZMod 24)) ↔ k ≡ l [ZMOD 4]) ∧
        (β (.ofAdd (k : ZMod 24)) (.ofAdd (l : ZMod 24)) ↔ k ≡ l [ZMOD 6])) ∧
      Nat.card (Multiplicative (ZMod 24)) = 24 ∧
      Nat.card α.Quotient = 4 ∧ Nat.card β.Quotient = 6 ∧
      ¬ Relation.ReflTransGen (fun a b => α a b ∨ β a b) (.ofAdd 0) (.ofAdd 1) ∧
      (¬ ∃ x, α x (.ofAdd 0) ∧ β x (.ofAdd 1)) ∧
      ((Multiplicative.ofAdd (0 : ZMod 24) ≠ .ofAdd 12) ∧ α (.ofAdd 12) (.ofAdd 0) ∧
        β (.ofAdd 12) (.ofAdd 0)) ∧
      ¬ ∀ (A : α.Quotient) (B : β.Quotient), ∃! x : Multiplicative (ZMod 24),
        (x : α.Quotient) = A ∧ (x : β.Quotient) = B := by
  have meet {G : Type u} [Group G] (α β : Con G)
      (h : ∀ x y, Relation.ReflTransGen (fun a b => α a b ∨ β a b) x y)
      (A : α.Quotient) (B : β.Quotient) :
      ∃ x : G, (x : α.Quotient) = A ∧ (x : β.Quotient) = B := by
    induction A using Con.induction_on with | _ a
    induction B using Con.induction_on with | _ c
    obtain ⟨b, hb, hc⟩ := short_cut α β (h a c)
    exact ⟨b, (Con.eq α).2 (α.symm hb), (Con.eq β).2 hc⟩
  refine ⟨fun G _ α β hG hα hβ h => ?_, fun G _ α β => ⟨fun x y k => α.inv k,
    fun a b c => exchange α β, fun h => ⟨fun x y => short_cut α β (h x y), meet α β h⟩⟩, ?_, ?_⟩
  · have card : Nat.card (α.Quotient × β.Quotient) = 24 := by rw [Nat.card_prod, hα, hβ]
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
    let f : G → α.Quotient × β.Quotient := fun x => (x, x)
    have sur : Function.Surjective f := fun ⟨A, B⟩ => by
      obtain ⟨x, hA, hB⟩ := meet α β h A B
      exact ⟨x, Prod.ext hA hB⟩
    have bij := sur.bijective_of_nat_card_le (by rw [hG, card])
    refine ⟨card, fun A B => ?_⟩
    obtain ⟨x, hx, un⟩ := bij.existsUnique (A, B)
    exact ⟨x, Prod.ext_iff.1 hx, fun y hy => un y (Prod.ext hy.1 hy.2)⟩
  · refine ⟨Con.ker (MonoidHom.fst _ _), Con.ker (MonoidHom.snd _ _),
      fun x y => ⟨Iff.rfl, Iff.rfl⟩, ?_, ?_, ?_, fun x y => ?_⟩
    · exact (Nat.card_prod _ _).trans (congrArg₂ (· * ·) (Nat.card_zmod 4) (Nat.card_zmod 6))
    · exact (Nat.card_congr (Con.quotientKerEquivOfSurjective _ Prod.fst_surjective).toEquiv).trans
        (Nat.card_zmod 4)
    · exact (Nat.card_congr (Con.quotientKerEquivOfSurjective _ Prod.snd_surjective).toEquiv).trans
        (Nat.card_zmod 6)
    · have p : Con.ker (MonoidHom.fst _ _) x (x.1, y.2) := rfl
      have q : Con.ker (MonoidHom.snd _ _) (x.1, y.2) y := rfl
      exact .tail (.single (Or.inl p)) (Or.inr q)
  · let f4 := ZMod.castHom (show 4 ∣ 24 by decide) (ZMod 4)
    let f6 := ZMod.castHom (show 6 ∣ 24 by decide) (ZMod 6)
    let f2 := ZMod.castHom (show 2 ∣ 24 by decide) (ZMod 2)
    let f := AddMonoidHom.toMultiplicative f4.toAddMonoidHom
    let g := AddMonoidHom.toMultiplicative f6.toAddMonoidHom
    have hf : Function.Surjective f := ZMod.ringHom_surjective f4
    have hg : Function.Surjective g := ZMod.ringHom_surjective f6
    have none : ¬ ∃ x, Con.ker f x (.ofAdd 0) ∧ Con.ker g x (.ofAdd 1) := by
      rintro ⟨x, p, q⟩
      exact (by decide : ∀ x : ZMod 24, f4 x = f4 0 → f6 x ≠ f6 1) x p q
    refine ⟨Con.ker f, Con.ker g, fun k l => ⟨?_, ?_⟩, Nat.card_zmod 24, ?_, ?_, fun h => ?_, none,
      ⟨by decide, (by decide : f4 12 = f4 0), (by decide : f6 12 = f6 0)⟩, fun h => ?_⟩
    · change f4 k = f4 l ↔ _
      rw [map_intCast, map_intCast]
      exact ZMod.intCast_eq_intCast_iff k l 4
    · change f6 k = f6 l ↔ _
      rw [map_intCast, map_intCast]
      exact ZMod.intCast_eq_intCast_iff k l 6
    · exact (Nat.card_congr (Con.quotientKerEquivOfSurjective f hf).toEquiv).trans (Nat.card_zmod 4)
    · exact (Nat.card_congr (Con.quotientKerEquivOfSurjective g hg).toEquiv).trans (Nat.card_zmod 6)
    · obtain ⟨b, p, q⟩ := short_cut _ _ h
      -- a step keeps the parity, and `0` is even while `1` is odd
      have p' : f2 0 = f2 b.toAdd :=
        (by decide : ∀ x y : ZMod 24, f4 x = f4 y → f2 x = f2 y) 0 b.toAdd p
      have q' : f2 b.toAdd = f2 1 :=
        (by decide : ∀ x y : ZMod 24, f6 x = f6 y → f2 x = f2 y) b.toAdd 1 q
      exact (by decide : f2 0 ≠ f2 1) (p'.trans q')
    · obtain ⟨x, ⟨p, q⟩, -⟩ := h (Con.toQuotient (.ofAdd (0 : ZMod 24)))
        (Con.toQuotient (.ofAdd (1 : ZMod 24)))
      exact none ⟨x, (Con.eq _).1 p, (Con.eq _).1 q⟩

end Arche.Drills.Items.ThreeCorners
