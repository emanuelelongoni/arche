import Arche.Developments.CountingThrough.Claim1
import Arche.Developments.CountingThrough.Claim4
import Arche.Lessons.Category.EndsExamples
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Drills.Items.CountingThrough

/-!
Certificates for the drills of
`library/drills/dev.cat.quotients.initial-iso.counting-through-everything.yaml`.

`Initial`, `Terminal` and `Null` are the words of the text: exactly one arrow to every object, exactly one
from every object, and both. A `System` is a set with a start and a step, and `s^[n] x` is `s` applied `n`
times to `x`.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Initial Terminal Null)
open Arche.Lessons.Category.ProductExamples (ThinOb)
open Arche.Developments.CountingThrough.Claim1
open Arche.Developments.CountingThrough.Claim4 (from_remainders remainders_initial)

universe u

/-! ### Where does the count lead? -/

/-- `f` sends `0` to the start `x`, and if `n` goes to `z`, then `n + 1` goes to `s z`. -/
def Follows {X : Type u} (x : X) (s : X → X) (f : ℕ → X) : Prop := f 0 = x ∧ ∀ n, f (n + 1) = s (f n)

theorem follows_iff {X : Type u} (x : X) (s : X → X) (f : ℕ → X) :
    Follows x s f ↔ f = fun n => s^[n] x := from_numbers x s f

/-- Drill `dev.cat.quotients.initial-iso.counting-through-everything/follow-the-steps`. For every start and
every rule there is exactly one way for the numbers to go. In the four rows it leads to `6`, `32`, `256`,
and to a pair with the first entry `55`. The first entries of the pairs of `0` to `10` are as listed. -/
theorem follow_the_steps :
    (∀ (X : Type u) (x : X) (s : X → X), ∃! f, Follows x s f) ∧
    (∀ f : ℕ → ZMod 7, Follows 3 (fun z => z + 1) f → (f 10).val = 6) ∧
    (∀ f : ℕ → ℕ, Follows 1 (fun z => 2 * z) f → f 5 = 32) ∧
    (∀ f : ℕ → ℕ, Follows 2 (fun z => z ^ 2) f → f 3 = 256) ∧
    (∀ f : ℕ → ℕ × ℕ, Follows (0, 1) (fun p => (p.2, p.1 + p.2)) f → (f 10).1 = 55 ∧
      (List.range 11).map (fun n => (f n).1) = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55]) := by
  refine ⟨fun X x s => ⟨_, (follows_iff x s _).mpr rfl, fun f h => (follows_iff x s f).mp h⟩,
    fun f h => ?_, fun f h => ?_, fun f h => ?_, fun f h => ?_⟩ <;>
  · rw [(follows_iff _ _ f).mp h]
    decide

/-- The clock with `n ≥ 1` hours `0, 1, …, n - 1`. It starts at `0`, the next hour after `k` is `k + 1`,
and after `n - 1` comes `0`. -/
def clock (n : ℕ) [NeZero n] : System.{0} where
  X := Fin n
  start := ⟨0, Nat.pos_of_neZero n⟩
  step k := if h : k.val + 1 < n then ⟨k.val + 1, h⟩ else ⟨0, Nat.pos_of_neZero n⟩

/-- After `k` steps the clock with `n` hours shows the remainder of `k`. -/
theorem clock_after (n : ℕ) [NeZero n] (k : ℕ) :
    ((clock n).step^[k] (clock n).start : Fin n).val = k % n := by
  induction k with
  | zero => exact (Nat.zero_mod n).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize (clock n).step^[k] (clock n).start = z at ih
    change Fin n at z
    have small := z.isLt
    have split : (k + 1) % n = (z.val + 1) % n := by rw [ih, Nat.mod_add_mod]
    rw [split]
    by_cases h : z.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      simp [clock, h]
    · have : z.val + 1 = n := by omega
      rw [this, Nat.mod_self]
      simp [clock, h]

/-- There is a map from the clock with `m` hours to a system exactly if the system is back at its start
after `m` steps. -/
theorem from_clock (m : ℕ) [NeZero m] (A : System.{0}) :
    Nonempty (clock m ⟶ A) ↔ A.step^[m] A.start = A.start := by
  constructor
  · rintro ⟨f⟩
    have round : (clock m).step^[m] (clock m).start = (clock m).start :=
      Fin.ext ((clock_after m m).trans (Nat.mod_self m))
    exact ((arrow_iterate f.2 m).symm.trans (congrArg f.1 round)).trans f.2.1
  · intro back
    refine ⟨⟨fun k : Fin m => A.step^[k.val] A.start, rfl, fun k => ?_⟩⟩
    change Fin m at k
    change A.step^[((clock m).step k : Fin m).val] A.start = A.step (A.step^[k.val] A.start)
    rw [← Function.iterate_succ_apply' A.step]
    by_cases h : k.val + 1 < m
    · simp [clock, h]
    · have small := k.isLt
      have last : k.val + 1 = m := by omega
      rw [Nat.succ_eq_add_one, last, back]
      simp [clock, h]

/-- From the clock with `m` hours there is a map to the clock with `n` hours exactly if `n` divides `m`. -/
theorem clock_to_clock (m n : ℕ) [NeZero m] [NeZero n] : Nonempty (clock m ⟶ clock n) ↔ n ∣ m := by
  rw [from_clock, Nat.dvd_iff_mod_eq_zero, ← clock_after n m]
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

/-- Drill `dev.cat.quotients.initial-iso.counting-through-everything/clocks`. From the clock with `12` hours
there is a map to the clocks with `1`, `4` and `12` hours (options 0, 1 and 4), and none to those with `5`
and `24` hours and to the numbers (options 2, 3 and 5). In general there is a map from the clock with `12`
hours to a set with a start and a step exactly if this is back at its start after `12` steps, for a clock
with `n` hours exactly if `n` divides `12`. There is never more than one. -/
theorem clocks :
    Nonempty (clock 12 ⟶ clock 1) ∧ Nonempty (clock 12 ⟶ clock 4) ∧ IsEmpty (clock 12 ⟶ clock 5) ∧
    IsEmpty (clock 12 ⟶ clock 24) ∧ Nonempty (clock 12 ⟶ clock 12) ∧ IsEmpty (clock 12 ⟶ numbers) ∧
    (∀ A : System.{0}, Nonempty (clock 12 ⟶ A) ↔ A.step^[12] A.start = A.start) ∧
    (∀ (n : ℕ) [NeZero n], Nonempty (clock 12 ⟶ clock n) ↔ n ∣ 12) ∧
    ∀ (A : System.{0}) (f g : clock 12 ⟶ A), f = g := by
  refine ⟨(clock_to_clock 12 1).mpr (by decide), (clock_to_clock 12 4).mpr (by decide),
    not_nonempty_iff.mp fun h => absurd ((clock_to_clock 12 5).mp h) (by decide),
    not_nonempty_iff.mp fun h => absurd ((clock_to_clock 12 24).mp h) (by decide),
    (clock_to_clock 12 12).mpr (by decide),
    not_nonempty_iff.mp fun h => absurd ((from_clock 12 numbers).mp h) ?_,
    from_clock 12, fun n _ => clock_to_clock 12 n, fun A f g => Subtype.ext (funext fun k => ?_)⟩
  · change (fun n : ℕ => n + 1)^[12] (0 : ℕ) ≠ (0 : ℕ)
    decide
  · change Fin 12 at k
    have reach : (clock 12).step^[k.val] (clock 12).start = k :=
      Fin.ext ((clock_after 12 k.val).trans (Nat.mod_eq_of_lt k.isLt))
    rw [← reach, arrow_iterate f.2, arrow_iterate g.2]

/-! ### How many beginnings? -/

/-- The positive integers, with one arrow `a → b` if `a` divides `b`, and none otherwise. -/
abbrev PositiveDivides : Type :=
  ThinOb (P := {n : ℤ // 0 < n}) (r := fun a b => a.1 ∣ b.1) (fun _ => dvd_rfl) fun _ _ _ => dvd_trans

/-- All integers, with one arrow `a → b` if `a` divides `b`, and none otherwise. -/
abbrev IntegerDivides : Type :=
  ThinOb (P := ℤ) (r := fun a b => a ∣ b) (fun _ => dvd_rfl) fun _ _ _ => dvd_trans

/-- The real numbers, with one arrow `a → b` if `a ≤ b`, and none otherwise. -/
abbrev RealOrder : Type := ThinOb (P := ℝ) (r := fun a b => a ≤ b) le_refl fun _ _ _ => le_trans

/-- The non-empty subsets of `{1, 2, 3}`, with one arrow `a → b` if `a ⊆ b`, and none otherwise. -/
abbrev Parts : Type :=
  ThinOb (P := {A : Set ℕ // A.Nonempty ∧ A ⊆ {1, 2, 3}}) (r := fun a b => a.1 ⊆ b.1)
    (fun _ => subset_rfl) fun _ _ _ => subset_trans

/-- Drill `dev.cat.quotients.initial-iso.counting-through-everything/count-initial`. In any such category an
object is initial exactly if it stands in the relation to all. The initial objects are `1` in the first line
and `1` and `-1` in the second, and there are none in the third and the fourth: the numbers are `1`, `2`,
`0`, `0`. -/
theorem count_initial :
    (∀ {P : Type u} {r : P → P → Prop} (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c)
      (a : ThinOb hr ht), Initial a ↔ ∀ x, r a x) ∧
    ({a : PositiveDivides | Initial a} = {(⟨1, one_pos⟩ : {n : ℤ // 0 < n})} ∧
      Nat.card {a : PositiveDivides // Initial a} = 1) ∧
    ((∀ a : IntegerDivides, Initial a ↔ a = (1 : ℤ) ∨ a = (-1 : ℤ)) ∧
      Nat.card {a : IntegerDivides // Initial a} = 2) ∧
    ((∀ a : RealOrder, ¬ Initial a) ∧ Nat.card {a : RealOrder // Initial a} = 0) ∧
    ((∀ a : Parts, ¬ Initial a) ∧ Nat.card {a : Parts // Initial a} = 0) := by
  have key : ∀ {P : Type u} {r : P → P → Prop} (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c)
      (a : ThinOb hr ht), Initial a ↔ ∀ x, r a x := fun hr ht a =>
    (Arche.Lessons.Category.EndsExamples.minimum_iff hr ht a).1
  have positive (a : PositiveDivides) : Initial a ↔ a = (⟨1, one_pos⟩ : {n : ℤ // 0 < n}) := by
    refine (Arche.Lessons.Category.EndsExamples.minimum_iff _ _ a).1.trans ⟨fun h => ?_, ?_⟩
    · have : a.1 ∣ 1 := h ⟨1, one_pos⟩
      exact Subtype.ext (Int.eq_one_of_dvd_one a.2.le this)
    · rintro rfl x
      exact one_dvd x.1
  have integer (a : IntegerDivides) : Initial a ↔ a = (1 : ℤ) ∨ a = (-1 : ℤ) := by
    refine (Arche.Lessons.Category.EndsExamples.minimum_iff _ _ a).1.trans ⟨fun h => ?_, ?_⟩
    · exact Int.isUnit_iff.mp (isUnit_of_dvd_one (h (1 : ℤ)))
    · rintro (rfl | rfl) x
      · exact one_dvd (α := ℤ) x
      · exact (neg_dvd (α := ℤ)).mpr (one_dvd _)
  have real (a : ℝ) : ¬ Initial (C := RealOrder) a := fun h => by
    have below : a ≤ a - 1 :=
      (Arche.Lessons.Category.EndsExamples.minimum_iff _ _ _).1.mp h (a - 1)
    exact absurd below (not_le.mpr (sub_one_lt a))
  have parts (a : Parts) : ¬ Initial a := fun h => by
    have all := (Arche.Lessons.Category.EndsExamples.minimum_iff _ _ a).1.mp h
    have one : a.1 ⊆ {1} := all ⟨{1}, ⟨1, rfl⟩, by simp⟩
    have two : a.1 ⊆ {2} := all ⟨{2}, ⟨2, rfl⟩, by simp⟩
    obtain ⟨z, hz⟩ := a.2.1
    exact absurd ((one hz).symm.trans (two hz)) (by decide)
  refine ⟨key, ⟨Set.ext positive, ?_⟩, ⟨integer, ?_⟩, ⟨real, ?_⟩, ⟨parts, ?_⟩⟩
  · exact Nat.card_eq_one_iff_exists.mpr ⟨⟨_, (positive _).mpr rfl⟩, fun a =>
      Subtype.ext ((positive _).mp a.2)⟩
  · refine Nat.card_eq_two_iff.mpr ⟨⟨(1 : ℤ), (integer _).mpr (.inl rfl)⟩,
      ⟨(-1 : ℤ), (integer _).mpr (.inr rfl)⟩, fun h => ?_, Set.eq_univ_of_forall fun a => ?_⟩
    · have : (1 : ℤ) = -1 := congrArg Subtype.val h
      omega
    · exact ((integer _).mp a.2).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  · exact Nat.card_eq_zero.mpr (.inl ⟨fun a => real _ a.2⟩)
  · exact Nat.card_eq_zero.mpr (.inl ⟨fun a => parts _ a.2⟩)

/-! ### What is forced on a ring? -/

/-- Drill `dev.cat.quotients.initial-iso.counting-through-everything/ring-maps`. The homomorphism from `ℤ` to
`ℤ/7` exists and sends `100` to `2`. From `ℤ/12` there is one homomorphism to `ℤ/4`, and there is none to
`ℤ/5` and none to `ℤ`. In general there is one to a ring `R`, commutative or not, exactly if twelve ones are
`0` in `R`, there is never a second, and it sends the element `k` to `k` ones. -/
theorem ring_maps :
    (Nonempty (ℤ →+* ZMod 7) ∧ ∀ f : ℤ →+* ZMod 7, (f 100).val = 2) ∧
    Nat.card (ZMod 12 →+* ZMod 4) = 1 ∧
    (IsEmpty (ZMod 12 →+* ZMod 5) ∧ Nat.card (ZMod 12 →+* ZMod 5) = 0) ∧
    (IsEmpty (ZMod 12 →+* ℤ) ∧ Nat.card (ZMod 12 →+* ℤ) = 0) ∧
    ∀ (R : Type u) [Ring R], (Nonempty (ZMod 12 →+* R) ↔ 12 • (1 : R) = 0) ∧
      (∀ f g : ZMod 12 →+* R, f = g) ∧ ∀ (f : ZMod 12 →+* R) (k : ZMod 12), f k = k.val • (1 : R) := by
  have five : IsEmpty (ZMod 12 →+* ZMod 5) :=
    not_nonempty_iff.mp fun h => absurd ((from_remainders 12 _).mp h) (by decide)
  have whole : IsEmpty (ZMod 12 →+* ℤ) :=
    not_nonempty_iff.mp fun h => absurd ((from_remainders 12 _).mp h) (by decide)
  refine ⟨⟨⟨Int.castRingHom _⟩, fun f => ?_⟩, ?_, ⟨five, Nat.card_eq_zero.mpr (.inl five)⟩,
    ⟨whole, Nat.card_eq_zero.mpr (.inl whole)⟩, fun R _ => ⟨from_remainders 12 R,
      fun f g => Subsingleton.elim f g, fun f k => ?_⟩⟩
  · rw [Subsingleton.elim f (Int.castRingHom _)]
    decide
  · exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, (from_remainders 12 _).mpr (by decide)⟩
  · rw [nsmul_one, ← map_natCast f, ZMod.natCast_zmod_val]

/-! ### Do both ends meet? -/

/-- The numbers from `1` to `10`, with one arrow `a → b` if `a ≤ b`, and none otherwise. -/
abbrev OneToTen : Type :=
  ThinOb (P := {n : ℕ // 1 ≤ n ∧ n ≤ 10}) (r := fun a b => a.1 ≤ b.1) (fun _ => le_rfl)
    fun _ _ _ => le_trans

/-- A real vector space is both initial and terminal exactly if it has only the element `0`. -/
theorem vector_null (V : ModuleCat.{u} ℝ) : Null V ↔ ∀ x : V, x = 0 := by
  constructor
  · intro h x
    obtain ⟨k, only⟩ := h.1 V
    have same : 𝟙 V = ModuleCat.ofHom (0 : V →ₗ[ℝ] V) := (only _).trans (only _).symm
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom same) x
  · intro zero
    refine ⟨fun W => ⟨ModuleCat.ofHom 0, fun g => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩,
      fun W => ⟨ModuleCat.ofHom 0, fun g => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩⟩
    · rw [zero x, map_zero, map_zero]
    · exact (zero _).trans (zero _).symm

/-- Drill `dev.cat.quotients.initial-iso.counting-through-everything/null-or-not`. Some object is both
initial and terminal among the sets with a marked element, the groups and the real vector spaces (options 1,
2 and 4), and none among the sets, the rings and the numbers from `1` to `10` (options 0, 3 and 5). The
second part names the ends as the explanation does. -/
theorem null_or_not :
    ((¬ ∃ Z : Type u, Null Z) ∧ (∃ Z : Pointed.{u}, Null Z) ∧ (∃ Z : GrpCat.{u}, Null Z) ∧
      (¬ ∃ Z : RingCat.{u}, Null Z) ∧ (∃ Z : ModuleCat.{u} ℝ, Null Z) ∧ ¬ ∃ Z : OneToTen, Null Z) ∧
    (∀ Z : Type u, (Initial Z ↔ IsEmpty Z) ∧ (Terminal Z ↔ ∃! _z : Z, True)) ∧
    (∀ Z : Pointed.{u}, Null Z ↔ ∀ x : Z, x = Z.point) ∧
    (∀ Z : GrpCat.{u}, Null Z ↔ ∀ x : Z, x = 1) ∧
    (∀ Z : RingCat.{u}, (Initial Z ↔ Nonempty (ℤ ≃+* Z)) ∧ (Terminal Z ↔ ∃ a : Z, ∀ x, x = a)) ∧
    (∀ Z : ModuleCat.{u} ℝ, Null Z ↔ ∀ x : Z, x = 0) ∧
    ∀ Z : OneToTen, (Initial Z ↔ Z.1 = 1) ∧ (Terminal Z ↔ Z.1 = 10) := by
  have pointed (Z : Pointed.{u}) : Null Z ↔ ∀ x : Z, x = Z.point :=
    ⟨fun h => (Arche.Lessons.Category.EndsExamples.pointedSets Z).1.mpr h.1,
      Arche.Lessons.Category.TerminalObjects.pointedNull Z⟩
  have groups (Z : GrpCat.{u}) : Null Z ↔ ∀ x : Z, x = 1 :=
    (Arche.Lessons.Category.TerminalObjects.trivialGroupExamples.1 Z).2.2.symm
  obtain ⟨-, ringInitial, ringTerminal, -, noRing⟩ := Arche.Lessons.Category.EndsExamples.rings.{u, u}
  have ten (Z : OneToTen) : (Initial Z ↔ Z.1 = 1) ∧ (Terminal Z ↔ Z.1 = 10) := by
    have ends := Arche.Lessons.Category.EndsExamples.minimum_iff _ _ Z
    have low := Z.2.1
    have high := Z.2.2
    refine ⟨ends.1.trans ⟨fun h => ?_, fun h x => ?_⟩, ends.2.trans ⟨fun h => ?_, fun h x => ?_⟩⟩
    · exact le_antisymm (h ⟨1, by decide⟩) low
    · exact h.le.trans x.2.1
    · exact le_antisymm high (h ⟨10, by decide⟩)
    · exact x.2.2.trans h.ge
  refine ⟨⟨Arche.Lessons.Category.TerminalObjects.nullExamples.2,
    ⟨⟨PUnit, PUnit.unit⟩, (pointed _).mpr fun _ => rfl⟩,
    ⟨GrpCat.of PUnit, (groups _).mpr fun _ => rfl⟩, noRing,
    ⟨ModuleCat.of ℝ PUnit, (vector_null _).mpr fun _ => rfl⟩, ?_⟩,
    fun Z => ⟨Arche.Lessons.Category.TerminalObjects.initialSet Z,
      Arche.Lessons.Category.TerminalObjects.terminalSet Z⟩,
    pointed, groups, fun Z => ⟨ringInitial Z, (ringTerminal Z).1⟩, vector_null, ten⟩
  rintro ⟨Z, i, t⟩
  have := (ten Z).1.mp i
  have := (ten Z).2.mp t
  omega

/-! ### In which category is it an end? -/

/-- `ℤ/6` belongs to the rings with the property `P`, and is initial among them, with all homomorphisms
between them. -/
def InitialAmong (P : ObjectProperty RingCat.{0}) : Prop :=
  ∃ h : P (RingCat.of (ZMod 6)), Initial (⟨RingCat.of (ZMod 6), h⟩ : P.FullSubcategory)

/-- In a ring with exactly six elements six ones have the sum `0`. -/
theorem six_elements (R : Type u) [Ring R] (h : Nat.card R = 6) : 6 • (1 : R) = 0 := by
  rw [← h]
  exact card_nsmul_eq_zero'

/-- Drill `dev.cat.quotients.initial-iso.counting-through-everything/remainders-as-an-end`. `ℤ/6` is initial
among the rings in which `6 = 0` and among those with exactly six elements (options 1 and 2). It is not
initial among all rings, nor among those in which `12 = 0` (options 0 and 4), where `ℤ` and `ℤ/12` receive no
homomorphism from it, and it does not belong to the rings in which `3 = 0` (option 3). In general there is a
homomorphism from `ℤ/6` to a ring `R` exactly if six ones give `0` in `R`, and never more than one. -/
theorem remainders_as_an_end :
    ¬ InitialAmong (fun _ => True) ∧
    InitialAmong (fun R => (6 : R) = 0) ∧
    InitialAmong (fun R => Nat.card R = 6) ∧
    (¬ InitialAmong (fun R => (3 : R) = 0) ∧ (3 : ZMod 6) ≠ 0) ∧
    ¬ InitialAmong (fun R => (12 : R) = 0) ∧
    (IsEmpty (ZMod 6 →+* ℤ) ∧ (12 : ZMod 12) = 0 ∧ IsEmpty (ZMod 6 →+* ZMod 12)) ∧
    ∀ (R : Type u) [Ring R], (Nonempty (ZMod 6 →+* R) ↔ 6 • (1 : R) = 0) ∧
      (∀ f g : ZMod 6 →+* R, f = g) ∧ (Nat.card R = 6 → 6 • (1 : R) = 0) := by
  have three : (3 : ZMod 6) ≠ 0 := by decide
  have whole : ¬ 6 • (1 : ℤ) = 0 := by decide
  have twelve : ¬ 6 • (1 : ZMod 12) = 0 := by decide
  refine ⟨fun ⟨h, i⟩ => whole ((remainders_initial h).mp i (RingCat.of ℤ) trivial),
    ⟨(by decide : (6 : ZMod 6) = 0), (remainders_initial _).mpr fun R h => ?_⟩,
    ⟨Nat.card_zmod 6, (remainders_initial _).mpr fun R h => six_elements R h⟩,
    ⟨fun ⟨h, _⟩ => three h, three⟩,
    fun ⟨h, i⟩ => twelve ((remainders_initial h).mp i (RingCat.of (ZMod 12))
      (by decide : (12 : ZMod 12) = 0)),
    ⟨not_nonempty_iff.mp fun h => whole ((from_remainders 6 _).mp h), by decide,
      not_nonempty_iff.mp fun h => twelve ((from_remainders 6 _).mp h)⟩,
    fun R _ => ⟨from_remainders 6 R, fun f g => Subsingleton.elim f g, six_elements R⟩⟩
  change 6 • (1 : R) = 0
  rw [nsmul_one]
  exact_mod_cast h

end Arche.Drills.Items.CountingThrough
