import Arche.Developments.SixPromises.Basic
import Arche.Developments.SixPromises.Claim14
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Data.Fintype.Order
import Mathlib.Order.CompleteLattice.PiLex
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Assignments

/-!
Certificates for what the assignments of the inquiry `line-gaps` (`library/inquiries/line-gaps.yaml`)
assert or let the reader find: the cuts of `maker`, the words of `dictionary`, and the sets of `room`
that take no room. What the assignments quote (Cantor, Suslin, Vitali) is not proved here.
-/

open Set

/-! ## `maker`: cuts -/

/-- A cut of an ordered set `α`, as the assignment defines it for the fractions: neither empty nor
everything, with each element it contains all smaller ones, and it has no largest element. -/
@[ext] structure Cut (α : Type*) [LinearOrder α] where
  carrier : Set α
  nonempty : carrier.Nonempty
  ne_univ : carrier ≠ univ
  lower : ∀ x ∈ carrier, ∀ y < x, y ∈ carrier
  no_max : ∀ x ∈ carrier, ∃ y ∈ carrier, x < y

namespace Cut

section Order
variable {α : Type*} [LinearOrder α]

/-- Whoever is not in a cut is above all its elements. -/
theorem lt_of_notMem (A : Cut α) {x y : α} (hx : x ∈ A.carrier) (hy : y ∉ A.carrier) : x < y := by
  by_contra! h
  rcases h.eq_or_lt with rfl | h
  · exact hy hx
  · exact hy (A.lower x hx y h)

theorem carrier_injective : Function.Injective (carrier : Cut α → Set α) := fun _ _ h => Cut.ext h

/-- One cut is at most another if it is contained in it. Of two cuts one contains the other. -/
noncomputable instance : LinearOrder (Cut α) where
  __ := PartialOrder.lift (carrier : Cut α → Set α) carrier_injective
  le_total A B := by
    by_contra! h
    obtain ⟨x, hx, hx'⟩ := not_subset.1 h.1
    obtain ⟨y, hy, hy'⟩ := not_subset.1 h.2
    exact lt_asymm (A.lt_of_notMem hx hy') (B.lt_of_notMem hy hx')
  toDecidableLE := Classical.decRel _

/-- What the order of cuts says. -/
theorem order (A B : Cut α) :
    (A ≤ B ↔ A.carrier ⊆ B.carrier) ∧ (A < B ↔ A.carrier ⊂ B.carrier) ∧ (A ≤ B ∨ B ≤ A) :=
  ⟨Iff.rfl, Iff.rfl, le_total A B⟩

/-- A set of cuts that is not empty and has an upper bound has a least one: the union. This holds
for the cuts of every ordered set. -/
theorem least_bound (S : Set (Cut α)) (ne : S.Nonempty) (bd : BddAbove S) :
    ∃ U : Cut α, U.carrier = (⋃ A ∈ S, A.carrier) ∧ IsLUB S U := by
  obtain ⟨A, hA⟩ := ne
  obtain ⟨B, hB⟩ := bd
  have sub : (⋃ A ∈ S, A.carrier) ⊆ B.carrier := iUnion₂_subset fun A hA => hB hA
  refine ⟨⟨⋃ A ∈ S, A.carrier, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := A.nonempty
    exact ⟨x, mem_biUnion hA hx⟩
  · exact fun h => B.ne_univ (univ_subset_iff.1 (h ▸ sub))
  · intro x hx y hy
    obtain ⟨C, hC, hx⟩ := mem_iUnion₂.1 hx
    exact mem_biUnion hC (C.lower x hx y hy)
  · intro x hx
    obtain ⟨C, hC, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨y, hy, h⟩ := C.no_max x hx
    exact ⟨y, mem_biUnion hC hy, h⟩
  · exact fun C hC => subset_biUnion_of_mem (u := fun A : Cut α => A.carrier) hC
  · exact fun C hC => iUnion₂_subset fun D hD => hC hD

/-- Everything below `x`, in an order without gaps between neighbours and without a first element. -/
def ray [DenselyOrdered α] [NoMinOrder α] (x : α) : Cut α where
  carrier := Iio x
  nonempty := exists_lt x
  ne_univ h := lt_irrefl x (h ▸ mem_univ x : x ∈ Iio x)
  lower _ hy _ hz := hz.trans hy
  no_max _ hy := let ⟨z, h1, h2⟩ := exists_between hy; ⟨z, h2, h1⟩

/-- Doing it again gives nothing new. If in `α` each set that is not empty and has an upper bound
has a least one, then each cut of `α` consists of everything below exactly one element. -/
theorem nothing_new (h : ∀ S : Set α, S.Nonempty → BddAbove S → ∃ s, IsLUB S s) (A : Cut α) :
    ∃! x : α, A.carrier = Iio x := by
  obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem _).1 A.ne_univ
  obtain ⟨s, hs⟩ := h A.carrier A.nonempty ⟨b, fun x hx => (A.lt_of_notMem hx hb).le⟩
  refine ⟨s, ?_, fun t ht => ?_⟩
  · ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := A.no_max x hx
      exact hxy.trans_le (hs.1 hy)
    · by_contra no
      exact absurd (hs.2 fun y hy => (A.lt_of_notMem hy no).le) (not_le.2 hx)
  · by_contra ne
    rcases lt_or_gt_of_ne ne with l | l
    · obtain ⟨y, hy, l'⟩ := (lt_isLUB_iff hs).1 l
      rw [ht] at hy
      exact lt_asymm hy l'
    · have m : s ∈ A.carrier := ht ▸ l
      obtain ⟨y, hy, l'⟩ := A.no_max s m
      exact absurd (hs.1 hy) (not_le.2 l')

/-- The cuts of the new numbers, that is, of the cuts of the fractions, are the new numbers again;
and so for the cuts of the real numbers, where also each ray is a cut. -/
theorem again :
    (∀ A : Cut (Cut ℚ), ∃! x : Cut ℚ, A.carrier = Iio x) ∧
    (∀ A : Cut ℝ, ∃! x : ℝ, A.carrier = Iio x) ∧ ∀ x : ℝ, ∃ A : Cut ℝ, A.carrier = Iio x :=
  ⟨nothing_new fun S a b => (least_bound S a b).imp fun _ h => h.2,
    nothing_new fun _ a b => ⟨_, isLUB_csSup a b⟩, fun x => ⟨ray x, rfl⟩⟩

/-- Among the whole numbers, with or without the negative ones, there is no cut at all: whatever
satisfies the first two conditions has a largest element. If the third condition is dropped, one
gets each whole number once. -/
theorem whole_numbers : IsEmpty (Cut ℤ) ∧ IsEmpty (Cut ℕ) ∧
    ∀ A : Set ℤ, (A.Nonempty ∧ A ≠ univ ∧ ∀ x ∈ A, ∀ y < x, y ∈ A) ↔ ∃! n : ℤ, A = Iic n := by
  refine ⟨⟨fun A => ?_⟩, ⟨fun A => ?_⟩, fun A => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem _).1 A.ne_univ
    obtain ⟨m, hm, g⟩ := Int.exists_greatest_of_bdd (P := (· ∈ A.carrier))
      ⟨b, fun x hx => (A.lt_of_notMem hx hb).le⟩ A.nonempty
    obtain ⟨y, hy, l⟩ := A.no_max m hm
    exact absurd (g y hy) (not_le.2 l)
  · obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem _).1 A.ne_univ
    have fin : A.carrier.Finite := (finite_Iio b).subset fun x hx => A.lt_of_notMem hx hb
    obtain ⟨m, hm, g⟩ := fin.exists_maximalFor id _ A.nonempty
    obtain ⟨y, hy, l⟩ := A.no_max m hm
    exact absurd (g hy l.le) (not_le.2 l)
  · rintro ⟨ne, nu, low⟩
    obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem _).1 nu
    obtain ⟨m, hm, g⟩ := Int.exists_greatest_of_bdd (P := (· ∈ A))
      ⟨b, fun x hx => by
        by_contra! l
        exact hb (low x hx b l)⟩ ne
    refine ⟨m, ?_, fun n hn => Iic_injective (hn.symm.trans ?_)⟩ <;>
    exact Subset.antisymm (fun x hx => g x hx) fun x hx =>
      (mem_Iic.1 hx).eq_or_lt.elim (fun e => e ▸ hm) (low m hm x)
  · rintro ⟨n, rfl, -⟩
    refine ⟨⟨n, mem_Iic.2 le_rfl⟩, fun h => ?_, fun x hx y hy => hy.le.trans hx⟩
    have : n + 1 ∈ Iic n := h ▸ mem_univ _
    simp at this

end Order

section Field
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Pointwise in
/-- The sum of two cuts of an ordered field: the set of all sums. It is a cut. -/
def add (A B : Cut K) : Cut K where
  carrier := A.carrier + B.carrier
  nonempty := A.nonempty.add B.nonempty
  ne_univ h := by
    obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem _).1 A.ne_univ
    obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem _).1 B.ne_univ
    obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 (h ▸ mem_univ (a + b) : a + b ∈ A.carrier + B.carrier)
    exact (add_lt_add (A.lt_of_notMem hx ha) (B.lt_of_notMem hy hb)).ne e
  lower := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ z hz
    have hz : z < x + y := hz
    exact ⟨z - y, A.lower x hx _ (by linarith), y, hy, sub_add_cancel z y⟩
  no_max := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨x', hx', l⟩ := A.no_max x hx
    exact ⟨x' + y, ⟨x', hx', y, hy, rfl⟩, add_lt_add_left l y⟩

/-- The opposite of a cut: all elements that are smaller than some `-x` with `x` outside of `A`.
It is a cut. -/
def neg (A : Cut K) : Cut K where
  carrier := {q | ∃ x ∉ A.carrier, q < -x}
  nonempty := by
    obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem _).1 A.ne_univ
    exact ⟨-a - 1, a, ha, by linarith⟩
  ne_univ h := by
    obtain ⟨a, ha⟩ := A.nonempty
    obtain ⟨x, hx, l⟩ : -a ∈ {q | ∃ x ∉ A.carrier, q < -x} := h ▸ mem_univ _
    linarith [A.lt_of_notMem ha hx]
  lower := fun _ ⟨x, hx, l⟩ _ hz => ⟨x, hx, hz.trans l⟩
  no_max := fun _ ⟨x, hx, l⟩ => let ⟨z, h1, h2⟩ := exists_between l; ⟨z, ⟨x, hx, h2⟩, h1⟩

/-- The first idea for the opposite, the set of all `-x` with `x` outside of the cut, fails for
the cut of each element `x`, for instance of 2: this set has a largest element, `-x`. -/
theorem naive_neg (x : K) : IsGreatest {q | ∃ y ∉ (ray x).carrier, q = -y} (-x) :=
  ⟨⟨x, lt_irrefl x, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (not_lt.1 hy)⟩

open Pointwise in
/-- In every ordered field the sum of cuts keeps the rules that do not speak of the opposite:
order of the terms, brackets, and the cut of 0; it respects the order, and the cut of a sum is the
sum of the cuts. -/
theorem add_rules (A B C : Cut K) : add A B = add B A ∧ add (add A B) C = add A (add B C) ∧
    add A (ray 0) = A ∧ (A ≤ B → add A C ≤ add B C) ∧
    ∀ x y : K, add (ray x) (ray y) = ray (x + y) := by
  refine ⟨Cut.ext (add_comm A.carrier B.carrier),
    Cut.ext (add_assoc A.carrier B.carrier C.carrier), Cut.ext (Subset.antisymm ?_ ?_),
    fun h => add_subset_add_right h, fun x y => Cut.ext (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact A.lower x hx _ (add_lt_of_neg_right x hy)
  · intro x hx
    obtain ⟨y, hy, l⟩ := A.no_max x hx
    exact ⟨y, hy, x - y, sub_neg.2 l, by simp⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact add_lt_add ha hb
  · intro z hz
    have hz : z < x + y := hz
    obtain ⟨a, h1, h2⟩ := exists_between (show z - y < x by linarith)
    exact ⟨a, h2, z - a, show z - a < y by linarith, by simp⟩

/-- The cut of the elements that are smaller than some natural number, if `z` is above all of
them. -/
def finite {z : K} (hz : ∀ n : ℕ, (n : K) < z) : Cut K where
  carrier := {x | ∃ n : ℕ, x < n}
  nonempty := ⟨0, 1, by simp⟩
  ne_univ h := by
    obtain ⟨n, hn⟩ : z ∈ {x : K | ∃ n : ℕ, x < n} := h ▸ mem_univ z
    exact lt_asymm hn (hz n)
  lower _ := fun ⟨n, hn⟩ _ hy => ⟨n, hy.trans hn⟩
  no_max _ := fun ⟨n, hn⟩ => ⟨(n : K), ⟨n + 1, by simp⟩, hn⟩

/-- The note of `maker`. In an ordered field with an infinitely large element let `A` be the cut of
everything below some natural number. Then `A + 1 = A`. So no cut at all can serve as an opposite of
`A`, also not `neg A`; if one could subtract, then 1 would be 0. -/
theorem no_subtraction {z : K} (hz : ∀ n : ℕ, (n : K) < z) :
    add (finite hz) (ray 1) = finite hz ∧ (∀ B, add (finite hz) B ≠ ray 0) ∧
    (ray 1 : Cut K) ≠ ray 0 := by
  have e : add (finite hz) (ray 1) = finite hz := by
    refine Cut.ext (Subset.antisymm ?_ ?_)
    · rintro _ ⟨x, ⟨n, hn⟩, y, hy, rfl⟩
      have hy : y < 1 := hy
      exact ⟨n + 1, by push_cast; exact add_lt_add hn hy⟩
    · rintro x ⟨n, hn⟩
      exact ⟨x, ⟨n, hn⟩, 0, one_pos, add_zero x⟩
  have ne : (ray 1 : Cut K) ≠ ray 0 := fun h => one_ne_zero (Iio_injective (congrArg carrier h))
  refine ⟨e, fun B hB => ne ?_, ne⟩
  calc ray 1 = add (ray 1) (ray 0) := (add_rules _ (ray 0) (ray 0)).2.2.1.symm
    _ = add (ray 1) (add (finite hz) B) := by rw [hB]
    _ = add (add (finite hz) (ray 1)) B := by
      rw [← (add_rules _ _ _).2.1, (add_rules (ray 1) (finite hz) B).1]
    _ = ray 0 := by rw [e, hB]

/-- There are such fields, for instance the hyperreal numbers. -/
theorem infinitely_large : ∃ z : Hyperreal, ∀ n : ℕ, (n : Hyperreal) < z :=
  ⟨Hyperreal.omega, fun n => by exact_mod_cast Hyperreal.coe_lt_omega n⟩

end Field

/-! ### The cuts of the fractions are the real numbers -/

/-- The fractions below the real number `x`. -/
def real (x : ℝ) : Cut ℚ where
  carrier := {q | (q : ℝ) < x}
  nonempty := exists_rat_lt x
  ne_univ h := by
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact lt_asymm hq (h ▸ mem_univ q : q ∈ {q : ℚ | (q : ℝ) < x})
  lower _ hq _ hr := show _ < x from lt_trans (Rat.cast_lt.2 hr) hq
  no_max q hq := by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show (q : ℝ) < x from hq)
    exact ⟨r, h2, Rat.cast_lt.1 h1⟩

/-- The cut `√2`, said with fractions only: the negative ones, and those whose square is below 2. -/
theorem sqrt_two : (real √2).carrier = {q : ℚ | q < 0 ∨ q ^ 2 < 2} := by
  ext q
  change (q : ℝ) < √2 ↔ q < 0 ∨ q ^ 2 < 2
  rcases lt_or_ge q 0 with h | h
  · have : (q : ℝ) < 0 := by exact_mod_cast h
    simp [h, this.trans_le (Real.sqrt_nonneg 2)]
  · have h' : (0 : ℝ) ≤ q := by exact_mod_cast h
    rw [Real.lt_sqrt h', or_iff_right (not_lt.2 h)]
    exact_mod_cast Iff.rfl

/-- The cut of a fraction. -/
theorem real_rat (r : ℚ) : real r = ray r := Cut.ext (by
  ext q; exact Rat.cast_lt (K := ℝ))

/-- Each cut of the fractions belongs to exactly one real number, and the order is the same. -/
theorem real_order : Function.Bijective real ∧ ∀ x y, real x ≤ real y ↔ x ≤ y := by
  have le : ∀ x y, real x ≤ real y ↔ x ≤ y := by
    intro x y
    refine ⟨fun h => ?_, fun h q (hq : (q : ℝ) < x) => show (q : ℝ) < y from hq.trans_le h⟩
    by_contra! l
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn l
    exact lt_asymm h1 (h h2)
  refine ⟨⟨fun x y h => le_antisymm ((le x y).1 h.le) ((le y x).1 h.ge), fun A => ?_⟩, le⟩
  obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem _).1 A.ne_univ
  have hs : IsLUB ((↑) '' A.carrier : Set ℝ) (sSup ((↑) '' A.carrier)) := isLUB_csSup
    (A.nonempty.image _) ⟨b, by
      rintro _ ⟨q, hq, rfl⟩
      exact_mod_cast (A.lt_of_notMem hq hb).le⟩
  refine ⟨sSup ((↑) '' A.carrier), Cut.ext (Subset.antisymm (fun q hq => ?_) fun q hq => ?_)⟩
  · obtain ⟨_, ⟨r, hr, rfl⟩, l⟩ := (lt_isLUB_iff hs).1 (show (q : ℝ) < _ from hq)
    exact A.lower r hr q (by exact_mod_cast l)
  · obtain ⟨r, hr, l⟩ := A.no_max q hq
    exact lt_of_lt_of_le (Rat.cast_lt.2 l) (hs.1 ⟨r, hr, rfl⟩)

/-- Sums, opposites and products of cuts are those of the real numbers. For positive numbers the
product consists of the fractions that are not positive and of the products of positive elements. -/
theorem real_arithmetic (x y : ℝ) :
    add (real x) (real y) = real (x + y) ∧ neg (real x) = real (-x) ∧
    (0 < x → 0 < y → (real (x * y)).carrier =
      {q | q ≤ 0 ∨ ∃ a ∈ (real x).carrier, ∃ b ∈ (real y).carrier, 0 < a ∧ 0 < b ∧ q = a * b}) := by
  refine ⟨Cut.ext (Subset.antisymm ?_ ?_), Cut.ext (Subset.antisymm ?_ ?_),
    fun hx hy => Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    change ((a + b : ℚ) : ℝ) < x + y
    push_cast
    exact add_lt_add ha hb
  · intro q hq
    have hq : (q : ℝ) < x + y := hq
    obtain ⟨a, h1, h2⟩ := exists_rat_btwn (show (q : ℝ) - y < x by linarith)
    refine ⟨a, h2, q - a, ?_, by simp⟩
    change ((q - a : ℚ) : ℝ) < y
    push_cast
    linarith
  · rintro q ⟨a, ha, l⟩
    have ha : x ≤ a := not_lt.1 ha
    have l : (q : ℝ) < -a := by exact_mod_cast l
    exact l.trans_le (neg_le_neg ha)
  · intro q hq
    have hq : (q : ℝ) < -x := hq
    obtain ⟨a, h1, h2⟩ := exists_rat_btwn (show x < -(q : ℝ) by linarith)
    exact ⟨a, lt_asymm h1, by
      have : (a : ℝ) < ((-q : ℚ) : ℝ) := by exact_mod_cast h2
      linarith [Rat.cast_lt.1 this]⟩
  · intro q hq
    have hq : (q : ℝ) < x * y := hq
    rcases le_or_gt q 0 with h | h
    · exact Or.inl h
    have h' : (0 : ℝ) < q := by exact_mod_cast h
    obtain ⟨a, h1, h2⟩ := exists_rat_btwn ((div_lt_iff₀ hy).2 hq)
    have pa : (0 : ℝ) < a := (div_pos h' hy).trans h1
    have pa' : 0 < a := by exact_mod_cast pa
    refine Or.inr ⟨a, h2, q / a, ?_, pa', div_pos h pa', by field_simp⟩
    change ((q / a : ℚ) : ℝ) < y
    push_cast
    rw [div_lt_iff₀ pa, mul_comm]
    exact (div_lt_iff₀ hy).1 h1
  · rintro q (h | ⟨a, ha, b, hb, pa, pb, rfl⟩)
    · have : (q : ℝ) ≤ 0 := by exact_mod_cast h
      exact this.trans_lt (mul_pos hx hy)
    · change ((a * b : ℚ) : ℝ) < x * y
      have pb : (0 : ℝ) < b := by exact_mod_cast pb
      push_cast
      exact mul_lt_mul'' ha hb (by exact_mod_cast pa.le) pb.le

/-- The tests of the assignment. The opposite of the cut 2 is the cut `-2`, that of `√2` is the cut
of `-√2`, `-A` is an opposite of each cut `A` of the fractions, and `√2` times `√2` is 2. -/
theorem tests : neg (ray 2 : Cut ℚ) = ray (-2) ∧ neg (real √2) = real (-√2) ∧
    (∀ A : Cut ℚ, add A (neg A) = ray 0) ∧
    (ray 2 : Cut ℚ).carrier = {q | q ≤ 0 ∨
      ∃ a ∈ (real √2).carrier, ∃ b ∈ (real √2).carrier, 0 < a ∧ 0 < b ∧ q = a * b} := by
  refine ⟨?_, (real_arithmetic _ 0).2.1, fun A => ?_, ?_⟩
  · rw [← real_rat, (real_arithmetic _ 0).2.1, ← real_rat]
    norm_num
  · obtain ⟨x, rfl⟩ := real_order.1.2 A
    rw [(real_arithmetic x 0).2.1, (real_arithmetic _ _).1, ← real_rat]
    norm_num
  · have p : 0 < √2 := by positivity
    rw [← (real_arithmetic _ _).2.2 p p, Real.mul_self_sqrt zero_le_two, ← real_rat]
    norm_num

end Cut

/-! ### Infinite decimals -/

/-- No number of digits is enough. Whatever `n` is, `0.33…3` and `0.66…6` with `n` digits can be
continued so that the sum is below 1, so that it is 1, and so that it is above 1. -/
theorem no_first_digit (n : ℕ) : ∃ x x' y : ℕ → Fin 10,
    (∀ i < n, x i = 3 ∧ x' i = 3) ∧ (∀ i, y i = 6) ∧
    Real.ofDigits x + Real.ofDigits y < 1 ∧
    Real.ofDigits (fun _ => (3 : Fin 10)) + Real.ofDigits y = 1 ∧
    1 < Real.ofDigits x' + Real.ofDigits y := by
  have key (d : Fin 10) : Real.ofDigits (fun i => if i = n then d else 3) +
      Real.ofDigits (fun _ => (6 : Fin 10)) = 1 + ((d : ℕ) - 3) * ((10 : ℝ) ^ (n + 1))⁻¹ := by
    have nine := (Real.summable_ofDigitsTerm (digits := fun _ => (9 : Fin 10))).hasSum
    have one : ∑' i, Real.ofDigitsTerm (fun _ => (9 : Fin 10)) i = 1 :=
      Real.ofDigits_const_last_eq_one 9
    rw [one] at nine
    refine ((Real.summable_ofDigitsTerm.hasSum).add Real.summable_ofDigitsTerm.hasSum).unique ?_
    convert nine.add (hasSum_ite_eq n (((d : ℕ) - 3 : ℝ) * ((10 : ℝ) ^ (n + 1))⁻¹)) using 2 with i
    by_cases h : i = n
    · simp [Real.ofDigitsTerm, h]
      ring
    · simp [Real.ofDigitsTerm, h]
      ring
  have pos : (0 : ℝ) < ((10 : ℝ) ^ (n + 1))⁻¹ := by positivity
  refine ⟨fun i => if i = n then 2 else 3, fun i => if i = n then 4 else 3, fun _ => 6,
    fun i hi => by simp [hi.ne], fun _ => rfl, ?_, ?_, ?_⟩
  · rw [key 2, show (((2 : Fin 10) : ℕ) : ℝ) = 2 by norm_num]
    linarith
  · have := key 3
    simpa using this
  · rw [key 4, show (((4 : Fin 10) : ℕ) : ℝ) = 4 by norm_num]
    linarith

/-! ## `dictionary`: words -/

/-- A word in the letters `a` and `b`, finite or going on for ever. At each place stands `1` for `a`,
`2` for `b`, or `0` if the word is over; after its end nothing comes any more. -/
@[ext] structure Word where
  letter : ℕ → Fin 3
  ends : ∀ n, letter n = 0 → letter (n + 1) = 0

/-- The order of the dictionary. -/
noncomputable instance : LinearOrder Word :=
  LinearOrder.lift' (fun w => toLex w.letter) fun _ _ h => Word.ext (toLex.injective h)

namespace Word

/-- A finite word is one that is over at some place. -/
def IsFinite (w : Word) : Prop := ∃ n, w.letter n = 0

theorem lt_iff {x y : Word} :
    x < y ↔ ∃ n, (∀ m < n, x.letter m = y.letter m) ∧ x.letter n < y.letter n := Iff.rfl

/-- The order is the one described: at the first place where the words differ, either the first has
`a` and the second `b`, or the first is over and the second is not. -/
theorem order {x y : Word} : x < y ↔ ∃ n, (∀ m < n, x.letter m = y.letter m) ∧
    ((x.letter n = 1 ∧ y.letter n = 2) ∨ (x.letter n = 0 ∧ y.letter n ≠ 0)) := by
  have : ∀ a b : Fin 3, a < b ↔ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b ≠ 0) := by decide
  simp only [lt_iff, this]

theorem stays (w : Word) {n m : ℕ} (h : w.letter n = 0) (hm : n ≤ m) : w.letter m = 0 := by
  induction hm with
  | refl => exact h
  | step _ ih => exact w.ends _ ih

/-- Up to the place `n` the letters of `w`, there the letter `c`, and then `d` for ever. -/
def patch (w : Word) (n : ℕ) (c d : Fin 3) (hw : ∀ m < n, w.letter m ≠ 0) (hc : c = 0 → d = 0) :
    Word where
  letter m := if m < n then w.letter m else if m = n then c else d
  ends m h := by
    rcases lt_trichotomy m n with l | rfl | l
    · simp only [l, ite_true] at h
      exact absurd h (hw m l)
    · simp only [lt_irrefl, ite_false, ite_true] at h
      simp [hc h, Nat.not_lt.2 (Nat.le_succ m)]
    · simp only [l.not_gt, l.ne', ite_false] at h
      simp [h, show ¬ m + 1 < n by omega, show m + 1 ≠ n by omega]

/-- Every set of words has a least upper bound `s`. (For the empty set it is the empty word.) Its
letters are found one after the other: among the words of the set that begin like `s` so far, take
the last letter that occurs at the next place. -/
theorem least_bound (S : Set Word) : ∃ s, IsLUB S s ∧ (S.Nonempty → ∀ n,
    (∃ x ∈ S, ∀ m ≤ n, x.letter m = s.letter m) ∧
    ∀ x ∈ S, (∀ m < n, x.letter m = s.letter m) → x.letter n ≤ s.letter n) := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · refine ⟨⟨fun _ => 0, fun _ h => h⟩, isLUB_empty_iff.2 fun w => ?_, fun h => absurd h (by simp)⟩
    by_contra! h
    obtain ⟨n, -, h⟩ := lt_iff.1 h
    exact absurd h (Fin.not_lt_zero _)
  let T : Set (Πₗ _ : ℕ, Fin 3) := (fun w : Word => toLex w.letter) '' S
  obtain ⟨t, ht⟩ : ∃ t, IsLUB T t := ⟨_, isLUB_sSup T⟩
  have up : ∀ x ∈ S, ∀ n, (∀ m < n, x.letter m = t m) → x.letter n ≤ t n := by
    intro x hx n h
    by_contra! l
    exact absurd (ht.1 ⟨x, hx, rfl⟩) (not_le.2 ⟨n, fun m hm => (h m hm).symm, l⟩)
  have att : ∀ n, ∃ x ∈ S, ∀ m < n, x.letter m = t m := by
    intro n
    induction n with
    | zero => exact ne.imp fun x hx => ⟨hx, by simp⟩
    | succ n ih =>
      by_contra! no
      have small : ∀ x ∈ S, (∀ m < n, x.letter m = t m) → x.letter n < t n := by
        intro x hx h
        refine lt_of_le_of_ne (up x hx n h) fun e => ?_
        obtain ⟨m, hm, d⟩ := no x hx
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with l | rfl
        · exact d (h m l)
        · exact d e
      have dec : ∀ a b : Fin 3, a < b → a ≤ b - 1 ∧ b - 1 < b := by decide
      let u : Πₗ _ : ℕ, Fin 3 := toLex fun m => if m < n then t m else if m = n then t n - 1 else 2
      have hu : u ∈ upperBounds T := by
        rintro _ ⟨x, hx, rfl⟩
        by_contra! l
        obtain ⟨k, hk, l⟩ := l
        change ∀ m < k, (if m < n then t m else if m = n then t n - 1 else 2) = x.letter m at hk
        change (if k < n then t k else if k = n then t n - 1 else 2) < x.letter k at l
        rcases lt_trichotomy k n with c | rfl | c
        · rw [ite_eq_left c] at l
          refine absurd (up x hx k fun m hm => ?_) (not_le.2 l)
          rw [← hk m hm, ite_eq_left (hm.trans c)]
        · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at l
          refine absurd (dec _ _ (small x hx fun m hm => ?_)).1 (not_le.2 l)
          rw [← hk m hm, ite_eq_left hm]
        · rw [ite_eq_right c.not_gt, ite_eq_right c.ne'] at l
          exact absurd l (by have : ∀ a : Fin 3, ¬ 2 < a := by decide
                             exact this _)
      obtain ⟨x, hx, h⟩ := ih
      refine absurd (ht.2 hu) (not_le.2 ⟨n, fun m hm => ?_, ?_⟩)
      · change (if m < n then t m else if m = n then t n - 1 else 2) = t m
        rw [ite_eq_left hm]
      · change (if n < n then t n else if n = n then t n - 1 else 2) < t n
        rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
        exact (dec _ _ (small x hx h)).2
  let s : Word := ⟨fun n => t n, fun n h => by
    obtain ⟨x, -, hx⟩ := att (n + 2)
    rw [← hx (n + 1) (by omega)]
    exact x.ends n (by rw [hx n (by omega)]; exact h)⟩
  refine ⟨s, ⟨fun x hx => ht.1 ⟨x, hx, rfl⟩, fun y hy => ?_⟩, fun _ n => ⟨?_, fun x hx => up x hx n⟩⟩
  · exact ht.2 (by rintro _ ⟨x, hx, rfl⟩; exact hy hx)
  · obtain ⟨x, hx, h⟩ := att (n + 1)
    exact ⟨x, hx, fun m hm => h m (by omega)⟩

/-- All pairs of neighbours. Nothing lies between `x < y` exactly if, after a common beginning `u`,
either `x` is over and `y` goes on with one `a` and is over, so that they are `u` and `ua`; or `x`
goes on with `abbb…` for ever, and `y` with one `b` and is over. -/
theorem neighbours (x y : Word) : x ⋖ y ↔ ∃ n, (∀ m < n, x.letter m = y.letter m) ∧
    y.letter (n + 1) = 0 ∧ ((x.letter n = 0 ∧ y.letter n = 1) ∨
      (x.letter n = 1 ∧ y.letter n = 2 ∧ ∀ m > n, x.letter m = 2)) := by
  have top : ∀ a : Fin 3, ¬ 2 < a := by decide
  constructor
  · rintro ⟨xy, no⟩
    obtain ⟨n, h, c⟩ := order.1 xy
    have hy : y.letter n ≠ 0 := by
      rcases c with c | c
      · rw [c.2]; decide
      · exact c.2
    have ny : ∀ m < n, y.letter m ≠ 0 := fun m hm e => hy (y.stays e hm.le)
    have nx : ∀ m < n, x.letter m ≠ 0 := fun m hm => h m hm ▸ ny m hm
    have lt : x.letter n < y.letter n := by
      rcases c with c | c
      · rw [c.1, c.2]; decide
      · rw [c.1]; exact Fin.pos_of_ne_zero c.2
    -- `y`, broken off after the place `n`
    have short : y.letter (n + 1) = 0 := by
      by_contra ne
      refine no (c := y.patch n (y.letter n) 0 ny fun _ => rfl) (lt_iff.2 ⟨n, ?_, ?_⟩)
        (lt_iff.2 ⟨n + 1, ?_, ?_⟩)
      · intro m hm; simp [patch, hm, h m hm]
      · simpa [patch] using lt
      · intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with l | rfl
        · simp [patch, l]
        · simp [patch]
      · simpa [patch] using Fin.pos_of_ne_zero ne
    refine ⟨n, h, short, ?_⟩
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · refine Or.inr ⟨c1, c2, ?_⟩
      -- the last word that begins like `x` up to the place `n`
      by_contra! ne
      let z := x.patch n 1 2 nx (by decide)
      have zy : z < y := lt_iff.2 ⟨n, fun m hm => by simp [z, patch, hm, h m hm],
        by simp [z, patch, c2]⟩
      refine no (c := z) (lt_of_le_of_ne ?_ ?_) zy
      · by_contra! l
        obtain ⟨k, -, l⟩ := lt_iff.1 l
        rcases lt_trichotomy k n with g | rfl | g
        · simp [z, patch, g] at l
        · simp [z, patch, c1] at l
        · simp only [z, patch, g.not_gt, g.ne', ite_false] at l
          exact top _ l
      · intro e
        obtain ⟨m, hm, ne⟩ := ne
        apply ne
        rw [e]
        simp [z, patch, hm.not_gt, (ne_of_gt hm : m ≠ n)]
    · refine Or.inl ⟨c1, ?_⟩
      by_contra ne
      have c3 : y.letter n = 2 := by
        have : ∀ a : Fin 3, a ≠ 0 → a ≠ 1 → a = 2 := by decide
        exact this _ c2 ne
      refine no (c := x.patch n 1 0 nx (by decide)) (lt_iff.2 ⟨n, ?_, ?_⟩) (lt_iff.2 ⟨n, ?_, ?_⟩)
      · intro m hm; simp [patch, hm]
      · simp [patch, c1]
      · intro m hm; simp [patch, hm, h m hm]
      · simp [patch, c3]
  · rintro ⟨n, h, hy, c⟩
    have lt : x.letter n < y.letter n := by
      rcases c with c | c
      · rw [c.1, c.2]; decide
      · rw [c.1, c.2.1]; decide
    refine ⟨lt_iff.2 ⟨n, h, lt⟩, fun z hz hz' => ?_⟩
    obtain ⟨p, hp, lp⟩ := lt_iff.1 hz
    obtain ⟨q, hq, lq⟩ := lt_iff.1 hz'
    have qn : n ≤ q := by
      by_contra! l
      -- then `z` leaves the common beginning, and goes below `x`
      rcases lt_trichotomy p q with g | rfl | g
      · rw [hq p g, h p (g.trans l)] at lp
        exact lt_irrefl _ lp
      · rw [h p l] at lp
        exact lt_asymm lp lq
      · rw [← hp q g, h q l] at lq
        exact lt_irrefl _ lq
    have q_eq : q = n := by
      refine le_antisymm (not_lt.1 fun l => ?_) qn
      rw [y.stays hy l] at lq
      exact Fin.not_lt_zero _ lq
    subst q_eq
    have pn : q ≤ p := by
      by_contra! l
      rw [hq p l, h p l] at lp
      exact lt_irrefl _ lp
    rcases pn.eq_or_lt with rfl | l
    · have : ∀ a b c : Fin 3, a < b → b < c → a = 0 ∧ c = 2 := by decide
      obtain ⟨e1, e2⟩ := this _ _ _ lp lq
      rcases c with c | c
      · rw [e2] at c; exact absurd c.2 (by decide)
      · rw [e1] at c; exact absurd c.1 (by decide)
    · rcases c with c | c
      · have : z.letter q = 0 := by rw [← hp q l, c.1]
        rw [z.stays this l.le] at lp
        exact Fin.not_lt_zero _ lp
      · rw [c.2.2 p l] at lp
        exact top _ lp

/-- The word `aa…a` with `k` letters. -/
def as (k : ℕ) : Word where
  letter m := if m < k then 1 else 0
  ends m h := by
    by_cases l : m < k
    · simp [l] at h
    · simp [show ¬ m + 1 < k by omega]

/-- The word `aa…ab` with `k` letters `a`. -/
def asb (k : ℕ) : Word where
  letter m := if m < k then 1 else if m = k then 2 else 0
  ends m h := by
    rcases lt_trichotomy m k with l | rfl | l
    · simp [l] at h
    · simp at h
    · simp [show ¬ m + 1 < k by omega, show m + 1 ≠ k by omega]

theorem as_finite (k : ℕ) : (as k).IsFinite := ⟨k, by simp [as]⟩
theorem asb_finite (k : ℕ) : (asb k).IsFinite := ⟨k + 1, by simp [asb]⟩

theorem as_lt {j k : ℕ} (h : j < k) : as j < as k :=
  lt_iff.2 ⟨j, fun m hm => by simp [as, hm, hm.trans h], by simp [as, h]⟩

theorem asb_lt {j k : ℕ} (h : j < k) : asb k < asb j :=
  lt_iff.2 ⟨j, fun m hm => by simp [asb, hm, hm.trans h], by simp [asb, h]⟩

theorem as_lt_asb (j k : ℕ) : as j < asb k := by
  rcases le_or_gt j k with h | h
  · refine lt_iff.2 ⟨j, fun m hm => by simp [as, asb, hm, hm.trans_le h], ?_⟩
    rcases h.eq_or_lt with rfl | h
    · simp [as, asb]
    · simp [as, asb, h]
  · exact lt_iff.2 ⟨k, fun m hm => by simp [as, asb, hm, hm.trans h], by simp [as, asb, h]⟩

/-- A finite word above all of `a`, `aa`, `aaa`, … is also above one of `b`, `ab`, `aab`, … -/
theorem below_bound {s : Word} (fin : s.IsFinite) (h : ∀ k, as k ≤ s) : ∃ k, asb k < s := by
  obtain ⟨n, hn⟩ := fin
  have ne : as (n + 1) ≠ s := by
    rintro rfl
    simp [as] at hn
  obtain ⟨k, hk, l⟩ := lt_iff.1 (lt_of_le_of_ne (h (n + 1)) ne)
  have kn : k < n := by
    by_contra! g
    rw [s.stays hn g] at l
    exact Fin.not_lt_zero _ l
  refine ⟨k + 1, lt_iff.2 ⟨k, fun m hm => ?_, ?_⟩⟩
  · rw [← hk m hm]
    simp [as, asb, show m ≤ k by omega, show m ≤ n by omega]
  · simp only [as, show k < n + 1 by omega, ite_true] at l
    simpa [asb] using l

end Word

/-- The dictionary of the finite words only. -/
abbrev FiniteWord := {w : Word // w.IsFinite}

/-- Among the finite words the set of `a`, `aa`, `aaa`, … (with the empty word) is not empty and has
an upper bound, for instance `b`, but no least one. -/
theorem no_least_word : ∃ S : Set FiniteWord, S = range (fun k => ⟨Word.as k, Word.as_finite k⟩) ∧
    S.Nonempty ∧ ⟨Word.asb 0, Word.asb_finite 0⟩ ∈ upperBounds S ∧ ¬ ∃ s, IsLUB S s := by
  refine ⟨_, rfl, range_nonempty _, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (Word.as_lt_asb k 0).le
  · rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := Word.below_bound s.2 fun k => hs.1 ⟨k, rfl⟩
    have : s ≤ ⟨Word.asb k, Word.asb_finite k⟩ :=
      hs.2 (by rintro _ ⟨j, rfl⟩; exact (Word.as_lt_asb j k).le)
    exact absurd this (not_le.2 hk)

/-! ### The promises, said with the order alone -/

section Promises
variable {α : Type*} [LinearOrder α]

/-- `x` converges to `s`, said with the order alone: from some place on all terms are above `p`, for
each `p < s`, and from some place on all terms are below `q`, for each `q > s`. (The two are asked
separately, since `s` may be the first or the last element.) -/
def OLim (x : ℕ → α) (s : α) : Prop :=
  (∀ p < s, ∃ N, ∀ n ≥ N, p < x n) ∧ ∀ q > s, ∃ N, ∀ n ≥ N, x n < q

variable (α)

/-- *Border* in an ordered set. -/
def OBorder : Prop := ∀ S : Set α, S.Nonempty → BddAbove S → ∃ s, IsLUB S s

/-- *Rise* in an ordered set. -/
def ORise : Prop := ∀ x : ℕ → α, Monotone x → BddAbove (range x) → ∃ s, OLim x s

/-- *Nest* in an ordered set. -/
def ONest : Prop := ∀ a b : ℕ → α, (∀ n, a n ≤ b n) →
  (∀ n, Icc (a (n + 1)) (b (n + 1)) ⊆ Icc (a n) (b n)) → ∃ s, ∀ n, s ∈ Icc (a n) (b n)

/-- *Select* in an ordered set. -/
def OSelect : Prop := ∀ (a b : α) (x : ℕ → α), (∀ n, x n ∈ Icc a b) →
  ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ s, OLim (fun k => x (i k)) s

/-- *Cover* in an ordered set. Open sets are those that are made from rays without their ends, by
finite intersections and any unions. -/
def OCover : Prop := ∀ a b : α, a ≤ b → ∀ C : Set (Set α),
  (∀ U ∈ C, @IsOpen α (Preorder.topology α) U) → Icc a b ⊆ ⋃₀ C →
  ∃ F ⊆ C, F.Finite ∧ Icc a b ⊆ ⋃₀ F

variable {α}

/-- For the elements of an ordered field, so for the real numbers, this is the usual limit. -/
theorem lim_usual {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : ℕ → K) (s : K) :
    OLim x s ↔ Lim x s := by
  constructor
  · rintro ⟨h1, h2⟩ e he
    obtain ⟨N, hN⟩ := h1 (s - e) (by linarith)
    obtain ⟨M, hM⟩ := h2 (s + e) (by linarith)
    refine ⟨max N M, fun n hn => abs_lt.2 ⟨?_, ?_⟩⟩
    · linarith [hN n ((le_max_left _ _).trans hn)]
    · linarith [hM n ((le_max_right _ _).trans hn)]
  · refine fun h => ⟨fun p hp => ?_, fun q hq => ?_⟩
    · obtain ⟨N, hN⟩ := h (s - p) (sub_pos.2 hp)
      exact ⟨N, fun n hn => by linarith [(abs_lt.1 (hN n hn)).1]⟩
    · obtain ⟨N, hN⟩ := h (q - s) (sub_pos.2 hq)
      exact ⟨N, fun n hn => by linarith [(abs_lt.1 (hN n hn)).2]⟩

/-- A rising sequence converges to `s` exactly if `s` is the least upper bound of its terms. -/
theorem rising_lim {x : ℕ → α} (hx : Monotone x) (s : α) : OLim x s ↔ IsLUB (range x) s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨n, rfl⟩
      by_contra! l
      obtain ⟨N, hN⟩ := h2 _ l
      exact absurd (hN _ (le_max_left N n)) (not_lt.2 (hx (le_max_right N n)))
    · by_contra! l
      obtain ⟨N, hN⟩ := h1 _ l
      exact absurd (hb ⟨N, rfl⟩) (not_le.2 (hN N le_rfl))
  · refine fun h => ⟨fun p hp => ?_, fun q hq => ⟨0, fun n _ => (h.1 ⟨n, rfl⟩).trans_lt hq⟩⟩
    obtain ⟨_, ⟨N, rfl⟩, l⟩ := (lt_isLUB_iff h).1 hp
    exact ⟨N, fun n hn => l.trans_le (hx hn)⟩

/-- If in an ordered set each set has a least upper bound, then it keeps the five promises that can
be stated with the order alone. -/
theorem keeps (h : ∀ S : Set α, ∃ s, IsLUB S s) :
    OBorder α ∧ ORise α ∧ ONest α ∧ OSelect α ∧ OCover α := by
  refine ⟨fun S _ _ => h S, fun x hx _ => (h _).imp fun s hs => (rising_lim hx s).2 hs, ?_, ?_, ?_⟩
  · intro a b ab sub
    have ma : Monotone a := monotone_nat_of_le_succ fun n => (sub n ⟨le_rfl, ab _⟩).1
    have mb : Antitone b := antitone_nat_of_succ_le fun n => (sub n ⟨ab _, le_rfl⟩).2
    obtain ⟨s, hs⟩ := h (range a)
    refine ⟨s, fun n => ⟨hs.1 ⟨n, rfl⟩, hs.2 ?_⟩⟩
    rintro _ ⟨m, rfl⟩
    exact (ma (le_max_left m n)).trans ((ab _).trans (mb (le_max_right m n)))
  · intro _ _ x _
    obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) x
    · refine ⟨g, g.strictMono, (h _).imp fun s hs => (rising_lim ?_ s).2 hs⟩
      exact (strictMono_nat_of_lt_succ fun n => hg n _ n.lt_succ_self).monotone
    · obtain ⟨s, hs⟩ := h (lowerBounds (range fun k => x (g k)))
      have anti : Antitone fun k => x (g k) := antitone_nat_of_succ_le fun n =>
        not_lt.1 (hg n _ n.lt_succ_self)
      have m : Monotone fun k => OrderDual.toDual (x (g k)) := fun _ _ h => anti h
      have := (rising_lim m (OrderDual.toDual s)).2 (isLUB_lowerBounds.1 hs).dual
      exact ⟨g, g.strictMono, s, this.2, this.1⟩
  · intro a b _ C op cov
    classical
    let _ : SupSet α := ⟨fun S => (h S).choose⟩
    let cl : CompleteLattice α := completeLatticeOfSup α fun S => (h S).choose_spec
    let _ : ConditionallyCompleteLinearOrder α :=
      { cl.toConditionallyCompleteLattice, ‹LinearOrder α› with
        csSup_of_not_bddAbove := fun s h => absurd (OrderTop.bddAbove s) h
        csInf_of_not_bddBelow := fun s h => absurd (OrderBot.bddBelow s) h }
    let : TopologicalSpace α := Preorder.topology α
    have : OrderTopology α := ⟨rfl⟩
    obtain ⟨t, ht⟩ := (isCompact_Icc (a := a) (b := b)).elim_finite_subcover (fun U : C => U.1)
      (fun U => op U.1 U.2) (by rwa [← sUnion_eq_iUnion])
    refine ⟨(↑) '' (t : Set C), by rintro _ ⟨U, -, rfl⟩; exact U.2, t.finite_toSet.image _, ?_⟩
    intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨U, ⟨U, hU, rfl⟩, hxU⟩

end Promises

/-- The dictionary with the infinite words keeps the five promises. -/
theorem dictionary_keeps : OBorder Word ∧ ORise Word ∧ ONest Word ∧ OSelect Word ∧ OCover Word :=
  keeps fun S => (Word.least_bound S).imp fun _ h => h.1

/-- The dictionary of the finite words keeps none of them. -/
theorem finite_dictionary_keeps_none : ¬ OBorder FiniteWord ∧ ¬ ORise FiniteWord ∧
    ¬ ONest FiniteWord ∧ ¬ OSelect FiniteWord ∧ ¬ OCover FiniteWord := by
  let x : ℕ → FiniteWord := fun k => ⟨Word.as k, Word.as_finite k⟩
  let y : ℕ → FiniteWord := fun k => ⟨Word.asb k, Word.asb_finite k⟩
  have hx : StrictMono x := fun _ _ h => Word.as_lt h
  have hy : StrictAnti y := fun _ _ h => Word.asb_lt h
  have hxy : ∀ j k, x j < y k := Word.as_lt_asb
  have key : ∀ s : FiniteWord, (∀ k, x k ≤ s) → ∃ k, y k < s := fun s h => Word.below_bound s.2 h
  have no : ∀ i : ℕ → ℕ, StrictMono i → ∀ s, ¬ OLim (fun k => x (i k)) s := by
    intro i hi s hs
    have hs := (rising_lim (hx.monotone.comp hi.monotone) s).1 hs
    obtain ⟨k, hk⟩ := key s fun k => (hx.monotone hi.le_apply).trans (hs.1 ⟨k, rfl⟩)
    exact absurd (hs.2 (by rintro _ ⟨j, rfl⟩; exact (hxy (i j) k).le)) (not_le.2 hk)
  have bd : ∀ n, x n ∈ Icc (x 0) (y 0) := fun n => ⟨hx.monotone n.zero_le, (hxy n 0).le⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, -, h1, h2, h3⟩ := no_least_word
    exact h3 (h S h1 ⟨_, h2⟩)
  · obtain ⟨s, hs⟩ := h x hx.monotone ⟨y 0, by rintro _ ⟨n, rfl⟩; exact (bd n).2⟩
    exact no id strictMono_id s hs
  · obtain ⟨s, hs⟩ := h x y (fun n => (hxy n n).le) fun n =>
      Icc_subset_Icc (hx.monotone n.le_succ) (hy.antitone n.le_succ)
    obtain ⟨k, hk⟩ := key s fun k => (hs k).1
    exact absurd (hs k).2 (not_le.2 hk)
  · obtain ⟨i, hi, s, hs⟩ := h _ _ x bd
    exact no i hi s hs
  · let : TopologicalSpace FiniteWord := Preorder.topology _
    have : OrderTopology FiniteWord := ⟨rfl⟩
    obtain ⟨F, sub, fin, cov⟩ := h (x 0) (y 0) (hxy 0 0).le
      (range (fun k => Iio (x k)) ∪ range fun k => Ioi (y k)) (by
        rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact isOpen_Iio (a := x k)
        · exact isOpen_Ioi (a := y k)) (by
        intro s _
        by_cases hs : ∀ k, x k ≤ s
        · obtain ⟨k, hk⟩ := key s hs
          exact ⟨_, Or.inr ⟨k, rfl⟩, hk⟩
        · push Not at hs
          obtain ⟨k, hk⟩ := hs
          exact ⟨_, Or.inl ⟨k, rfl⟩, hk⟩)
    have : ∃ N, ∀ U ∈ F, x N ∉ U := by
      have : ∀ U ∈ F, ∃ N, ∀ n ≥ N, x n ∉ U := by
        intro U hU
        rcases sub hU with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k, fun n hn => not_lt.2 (hx.monotone hn)⟩
        · exact ⟨0, fun n _ => (hxy n k).not_gt⟩
      choose! N hN using this
      obtain ⟨M, hM⟩ := (fin.image N).bddAbove
      exact ⟨M, fun U hU => hN U hU M (hM ⟨U, hU, rfl⟩)⟩
    obtain ⟨N, hN⟩ := this
    obtain ⟨U, hU, hxU⟩ := cov (bd N)
    exact hN U hU hxU

/-- *Settle* cannot be stated with the order alone. The whole line and the numbers between `-1` and
`1` have the same order; but the numbers 0, 1, 2, … do not settle among themselves, and their
partners do. -/
theorem settle_needs_more : ∃ f : ℝ ≃o Ioo (-1 : ℝ) 1,
    ¬ Settles (fun n : ℕ => (n : ℝ)) ∧ Settles fun n : ℕ => (f n : ℝ) := by
  refine ⟨orderIsoIooNegOneOne ℝ, fun h => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := h 1 one_pos
    have := hN (N + 1) (by omega) N le_rfl
    simp at this
  · -- a rising sequence of real numbers below 1 settles
    set f := orderIsoIooNegOneOne ℝ
    have mono : Monotone fun n : ℕ => (f n : ℝ) := fun m n h => f.monotone (Nat.cast_le.2 h)
    have bd : BddAbove (range fun n : ℕ => (f n : ℝ)) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact (f n).2.2.le⟩
    have hs := isLUB_csSup (range_nonempty _) bd
    intro e he
    obtain ⟨_, ⟨N, rfl⟩, l⟩ := (lt_isLUB_iff hs).1 (sub_lt_self _ he)
    refine ⟨N, fun m hm n hn => abs_lt.2 ⟨?_, ?_⟩⟩
    · linarith [mono hm, hs.1 ⟨n, rfl⟩]
    · linarith [mono hn, hs.1 ⟨m, rfl⟩]

/-! ### The list of properties -/

section List
variable (α : Type*) [LinearOrder α]

/-- Nobody is first or last. -/
def NoEnds : Prop := (∀ x : α, ∃ y, y < x) ∧ ∀ x : α, ∃ y, x < y

/-- Between any two there is another. -/
def Between : Prop := ∀ x y : α, x < y → ∃ z, x < z ∧ z < y

/-- There is a sequence such that between any two there is a member of it. -/
def Listed : Prop := ∃ q : ℕ → α, ∀ x y : α, x < y → ∃ n, x < q n ∧ q n < y

end List

theorem unit_lub (S : Set (Icc (0 : ℝ) 1)) : ∃ s, IsLUB S s := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨⟨0, by simp⟩, isLUB_empty_iff.2 fun y => y.2.1⟩
  · have hs : IsLUB ((↑) '' S : Set ℝ) (sSup ((↑) '' S)) :=
      isLUB_csSup ⟨_, x, hx, rfl⟩ ⟨1, by rintro _ ⟨y, -, rfl⟩; exact y.2.2⟩
    refine ⟨⟨_, x.2.1.trans (hs.1 ⟨x, hx, rfl⟩), hs.2 (by rintro _ ⟨y, -, rfl⟩; exact y.2.2)⟩,
      fun y hy => hs.1 ⟨y, hy, rfl⟩, fun b hb => hs.2 ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hb hy

/-- In the order of a dictionary, a product of two orders in which each set has a least upper bound
is such an order again. -/
theorem lex_lub {α β : Type*} [LinearOrder α] [LinearOrder β] (hα : ∀ S : Set α, ∃ s, IsLUB S s)
    (hβ : ∀ S : Set β, ∃ s, IsLUB S s) (S : Set (α ×ₗ β)) : ∃ s, IsLUB S s := by
  obtain ⟨s, hs⟩ := hα {a | ∃ b, toLex (a, b) ∈ S}
  obtain ⟨t, ht⟩ := hβ {b | toLex (s, b) ∈ S}
  refine ⟨toLex (s, t), fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
    refine Prod.Lex.toLex_le_toLex.2 ?_
    rcases (hs.1 ⟨b, hp⟩).lt_or_eq with l | rfl
    · exact Or.inl l
    · exact Or.inr ⟨rfl, ht.1 hp⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
    refine Prod.Lex.toLex_le_toLex.2 ?_
    have l : s ≤ a := hs.2 fun c ⟨d, hd⟩ =>
      (Prod.Lex.toLex_le_toLex.1 (hp hd)).elim (fun h => h.le) fun h => h.1.le
    rcases l.lt_or_eq with l | rfl
    · exact Or.inl l
    · exact Or.inr ⟨rfl, ht.2 fun d hd =>
        (Prod.Lex.toLex_le_toLex.1 (hp hd)).elim (fun h => absurd h (lt_irrefl _)) fun h => h.2⟩

/-- The points of a square with its edges, in the order of a dictionary, but without the first and
the last corner. -/
abbrev Square := {p : Icc (0 : ℝ) 1 ×ₗ Icc (0 : ℝ) 1 // p ≠ toLex (0, 0) ∧ p ≠ toLex (1, 1)}

/-- The square without its first and last corner lacks only the last property of the list. -/
theorem square : NoEnds Square ∧ Between Square ∧ OBorder Square ∧ ¬ Listed Square := by
  have btw : ∀ {x y : Icc (0 : ℝ) 1}, x < y → ∃ z, x < z ∧ z < y := by
    intro x y h
    obtain ⟨z, h1, h2⟩ := exists_between (show (x : ℝ) < y from h)
    exact ⟨⟨z, x.2.1.trans h1.le, h2.le.trans y.2.2⟩, h1, h2⟩
  have n0 : ∀ x : Icc (0 : ℝ) 1, 0 ≤ x := fun x => x.2.1
  have n1 : ∀ x : Icc (0 : ℝ) 1, x ≤ 1 := fun x => x.2.2
  have bet : ∀ p q : Icc (0 : ℝ) 1 ×ₗ Icc (0 : ℝ) 1, p < q → ∃ r, p < r ∧ r < q := by
    intro p q h
    obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
    obtain ⟨⟨c, d⟩, rfl⟩ := toLex.surjective q
    rcases Prod.Lex.toLex_lt_toLex.1 h with l | ⟨rfl : a = c, l⟩
    · obtain ⟨z, h1, h2⟩ := btw l
      exact ⟨toLex (z, 0), Prod.Lex.toLex_lt_toLex.2 (Or.inl h1),
        Prod.Lex.toLex_lt_toLex.2 (Or.inl h2)⟩
    · obtain ⟨z, h1, h2⟩ := btw l
      exact ⟨toLex (a, z), Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h1⟩),
        Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h2⟩)⟩
  have first : ∀ p : Icc (0 : ℝ) 1 ×ₗ Icc (0 : ℝ) 1, toLex (0, 0) ≤ p := by
    intro p
    obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
    refine Prod.Lex.toLex_le_toLex.2 ((n0 a).lt_or_eq.imp_right fun h => ⟨h, n0 b⟩)
  have last : ∀ p : Icc (0 : ℝ) 1 ×ₗ Icc (0 : ℝ) 1, p ≤ toLex (1, 1) := by
    intro p
    obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
    refine Prod.Lex.toLex_le_toLex.2 ((n1 a).lt_or_eq.imp_right fun h => ⟨h, n1 b⟩)
  refine ⟨⟨fun p => ?_, fun p => ?_⟩, fun p q h => ?_, fun S ne bd => ?_, ?_⟩
  · obtain ⟨r, h1, h2⟩ := bet _ _ (lt_of_le_of_ne (first p) p.2.1.symm)
    exact ⟨⟨r, h1.ne', (h2.trans_le (last _)).ne⟩, h2⟩
  · obtain ⟨r, h1, h2⟩ := bet _ _ (lt_of_le_of_ne (last p) p.2.2)
    exact ⟨⟨r, ((first _).trans_lt h1).ne', h2.ne⟩, h1⟩
  · obtain ⟨r, h1, h2⟩ := bet _ _ (show p.1 < q.1 from h)
    exact ⟨⟨r, ((first _).trans_lt h1).ne', (h2.trans_le (last _)).ne⟩, h1, h2⟩
  · obtain ⟨p, hp⟩ := ne
    obtain ⟨b, hb⟩ := bd
    obtain ⟨s, hs⟩ := lex_lub unit_lub unit_lub ((↑) '' S)
    have ps : p.1 ≤ s := hs.1 ⟨p, hp, rfl⟩
    have sb : s ≤ b.1 := hs.2 (by rintro _ ⟨q, hq, rfl⟩; exact hb hq)
    refine ⟨⟨s, ((lt_of_le_of_ne (first _) p.2.1.symm).trans_le ps).ne',
      (sb.trans_lt (lt_of_le_of_ne (last _) b.2.2)).ne⟩, fun q hq => hs.1 ⟨q, hq, rfl⟩,
      fun c hc => hs.2 ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hc hq
  · -- on each upright line there would have to be a member of the sequence
    rintro ⟨q, hq⟩
    let u : Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩
    let v : Icc (0 : ℝ) 1 := ⟨2 / 3, by norm_num, by norm_num⟩
    have uv : u < v := show (1 / 3 : ℝ) < 2 / 3 by norm_num
    have u0 : 0 < u := show (0 : ℝ) < 1 / 3 by norm_num
    have v1 : v < 1 := show (2 / 3 : ℝ) < 1 by norm_num
    have ok : ∀ x w : Icc (0 : ℝ) 1, 0 < w → w < 1 →
        toLex (x, w) ≠ toLex (0, 0) ∧ toLex (x, w) ≠ toLex (1, 1) := by
      intro x w h0 h1
      constructor <;> intro e <;> have e := congrArg Prod.snd (toLex.injective e)
      · exact h0.ne' e
      · exact h1.ne e
    choose n h1 h2 using fun x : Icc (0 : ℝ) 1 =>
      hq ⟨toLex (x, u), ok x u u0 (uv.trans v1)⟩ ⟨toLex (x, v), ok x v (u0.trans uv) v1⟩
        (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, uv⟩))
    have fst : ∀ x, (ofLex (q (n x)).1).1 = x := by
      intro x
      refine le_antisymm ?_ ?_
      · exact (Prod.Lex.lt_iff.1 (h2 x)).elim (fun h => h.le) fun h => h.1.le
      · exact (Prod.Lex.lt_iff.1 (h1 x)).elim (fun h => h.le) fun h => h.1.le
    have inj : Function.Injective n := fun x y h => by rw [← fst x, ← fst y, h]
    have c : (Icc (0 : ℝ) 1).Countable := inj.countable
    exact (Cardinal.Real.Icc_countable_iff.1 c).not_gt zero_lt_one

/-- The second property of the list follows from the fourth, in every ordered set. -/
theorem second_from_fourth {α : Type*} [LinearOrder α] : Listed α → Between α :=
  fun ⟨q, hq⟩ x y h => let ⟨n, hn⟩ := hq x y h; ⟨q n, hn⟩

/-- About the list that is quoted from Cantor. The line has the four properties. The interval from 0
to 1 lacks only the first, the fractions lack only the third, the square without two corners lacks
only the fourth. But no order lacks only the second: it follows from the fourth
(`second_from_fourth`). The whole numbers
lack it if the fourth is weakened to "between any two, ends included". -/
theorem the_list :
    (NoEnds ℝ ∧ Between ℝ ∧ OBorder ℝ ∧ Listed ℝ) ∧
    (¬ NoEnds (Icc (0 : ℝ) 1) ∧ Between (Icc (0 : ℝ) 1) ∧ OBorder (Icc (0 : ℝ) 1) ∧
      Listed (Icc (0 : ℝ) 1)) ∧
    (NoEnds ℚ ∧ Between ℚ ∧ ¬ OBorder ℚ ∧ Listed ℚ) ∧
    (NoEnds Square ∧ Between Square ∧ OBorder Square ∧ ¬ Listed Square) ∧
    (NoEnds ℤ ∧ ¬ Between ℤ ∧ OBorder ℤ ∧
      ∃ q : ℕ → ℤ, ∀ x y : ℤ, x < y → ∃ n, x ≤ q n ∧ q n ≤ y) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have unit : Listed (Icc (0 : ℝ) 1) := by
    have c : {x : Icc (0 : ℝ) 1 | ∃ r : ℚ, (r : ℝ) = x}.Countable :=
      ((countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective).mono fun _ h => h
    obtain ⟨q, hq⟩ := c.exists_eq_range ⟨0, 0, by simp⟩
    refine ⟨q, fun x y h => ?_⟩
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show (x : ℝ) < y from h)
    obtain ⟨n, hn⟩ : (⟨r, x.2.1.trans h1.le, h2.le.trans y.2.2⟩ : Icc (0 : ℝ) 1) ∈ range q :=
      hq ▸ ⟨r, rfl⟩
    exact ⟨n, by rw [hn]; exact ⟨h1, h2⟩⟩
  refine ⟨⟨⟨exists_lt, exists_gt⟩, fun _ _ => exists_between, fun _ a b => ⟨_, isLUB_csSup a b⟩,
    fun n => e n, fun x y h => ?_⟩, ⟨fun h => ?_, second_from_fourth unit, fun S _ _ => unit_lub S, unit⟩,
    ⟨⟨exists_lt, exists_gt⟩, fun _ _ => exists_between, fun h => ?_, e, fun x y h => ?_⟩, square,
    ⟨exists_lt, exists_gt⟩, fun h => ?_, fun S a b => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := exists_rat_btwn h
    obtain ⟨n, rfl⟩ := he r
    exact ⟨n, hr⟩
  · obtain ⟨y, hy⟩ := h.1 0
    exact absurd y.2.1 (not_le.2 hy)
  · obtain ⟨s, hs⟩ := h _ (Cut.real √2).nonempty (by
      obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem _).1 (Cut.real √2).ne_univ
      exact ⟨b, fun x hx => (Cut.lt_of_notMem _ hx hb).le⟩)
    have e : √2 = s := by
      refine le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
      · obtain ⟨r, h1, h2⟩ := exists_rat_btwn l
        exact absurd (hs.1 h2) (not_le.2 (by exact_mod_cast h1))
      · obtain ⟨r, h1, h2⟩ := exists_rat_btwn l
        refine absurd (hs.2 fun x (hx : (x : ℝ) < √2) => ?_) (not_le.2 (by exact_mod_cast h2))
        exact_mod_cast (hx.trans h1).le
    exact irrational_sqrt_two ⟨s, e.symm⟩
  · obtain ⟨z, hz⟩ := exists_between h
    obtain ⟨n, rfl⟩ := he z
    exact ⟨n, hz⟩
  · obtain ⟨z, h1, h2⟩ := h 0 1 one_pos
    omega
  · exact ⟨_, isLUB_csSup a b⟩
  · obtain ⟨q, hq⟩ := exists_surjective_nat ℤ
    exact ⟨q, fun x y h => let ⟨n, hn⟩ := hq x; ⟨n, hn.ge, hn.le.trans h.le⟩⟩

/-- The dictionary with the infinite words has a first word (the empty one) and a last one (`bbb…`),
and it has neighbours; of the list only the third property is left. -/
theorem dictionary_on_the_list : (∃ x : Word, ∀ y, x ≤ y) ∧ (∃ x : Word, ∀ y, y ≤ x) ∧
    ¬ Between Word ∧ OBorder Word ∧ ¬ Listed Word := by
  have nb : ¬ Between Word := fun h => by
    obtain ⟨z, h1, h2⟩ := h (Word.as 0) (Word.as 1) (Word.as_lt one_pos)
    exact ((Word.neighbours _ _).2 ⟨0, by simp, by simp [Word.as], Or.inl (by simp [Word.as])⟩).2
      h1 h2
  refine ⟨?_, ?_, nb, dictionary_keeps.1, fun ⟨q, hq⟩ => nb (second_from_fourth ⟨q, hq⟩)⟩
  · obtain ⟨s, hs, -⟩ := Word.least_bound ∅
    exact ⟨s, isLUB_empty_iff.1 hs⟩
  · obtain ⟨s, hs, -⟩ := Word.least_bound univ
    exact ⟨s, fun y => hs.1 (mem_univ y)⟩

/-! ## `room`: sets that take no room -/

/-- `S` takes no room: for every `ε > 0` it is covered by a list of open intervals whose lengths add
up to less than `ε`. (A finite list can be made longer by very short intervals.) -/
def NoRoom (S : Set ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ l r : ℕ → ℝ, (∀ n, l n < r n) ∧
  S ⊆ (⋃ n, Ioo (l n) (r n)) ∧ ∃ t < ε, HasSum (fun n => r n - l n) t

/-- The intervals may be listed in any way. -/
theorem relist {ι : Type*} [Countable ι] [Infinite ι] {S : Set ℝ} {ε t : ℝ} (l r : ι → ℝ)
    (pos : ∀ i, l i < r i) (cov : S ⊆ ⋃ i, Ioo (l i) (r i)) (ht : t < ε)
    (sum : HasSum (fun i => r i - l i) t) : ∃ l r : ℕ → ℝ, (∀ n, l n < r n) ∧
      S ⊆ (⋃ n, Ioo (l n) (r n)) ∧ ∃ t < ε, HasSum (fun n => r n - l n) t := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
  refine ⟨l ∘ e, r ∘ e, fun n => pos _, fun x hx => ?_, t, ht, e.hasSum_iff.2 sum⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (cov hx)
  exact mem_iUnion.2 ⟨e.symm i, by simpa using hi⟩

theorem halves (c : ℝ) : HasSum (fun n : ℕ => c / 2 * (1 / 2) ^ n) c := by
  simpa using hasSum_geometric_two.mul_left (c / 2)

theorem NoRoom.mono {S T : Set ℝ} (h : NoRoom T) (st : S ⊆ T) : NoRoom S := fun ε he =>
  let ⟨l, r, a, b, c⟩ := h ε he; ⟨l, r, a, st.trans b, c⟩

/-- Each set that fits into a list takes no room: over the member number `n` of the list open an
interval of the length `ε / 2 ^ (n + 2)`. -/
theorem noRoom_of_list {S : Set ℝ} (hS : S.Countable) : NoRoom S := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, S ⊆ range p := by
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, empty_subset _⟩
    · exact (hS.exists_eq_range ne).imp fun _ h => h.le
  intro ε he
  have pos : ∀ n : ℕ, 0 < ε / 2 / 2 * (1 / 2) ^ n := fun n => by positivity
  refine ⟨fun n => p n - ε / 2 / 2 * (1 / 2) ^ n / 2, fun n => p n + ε / 2 / 2 * (1 / 2) ^ n / 2,
    fun n => by linarith [pos n], fun x hx => ?_, ε / 2, by linarith, ?_⟩
  · obtain ⟨n, rfl⟩ := hp hx
    exact mem_iUnion.2 ⟨n, by linarith [pos n], by linarith [pos n]⟩
  · convert halves (ε / 2) using 2 with n
    ring

/-- A list of sets, each of which takes no room, takes no room together: for the set number `n`
allow only the width `ε / 2 ^ (n + 2)`. -/
theorem noRoom_union {S : ℕ → Set ℝ} (h : ∀ n, NoRoom (S n)) : NoRoom (⋃ n, S n) := by
  intro ε he
  have pos : ∀ n : ℕ, 0 < ε / 2 / 2 * (1 / 2) ^ n := fun n => by positivity
  choose l r lr cov t ht sum using fun n => h n _ (pos n)
  have nn : ∀ n, 0 ≤ t n := fun n => (sum n).nonneg fun i => (sub_pos.2 (lr n i)).le
  have st : Summable t := (halves (ε / 2)).summable.of_nonneg_of_le nn fun n => (ht n).le
  refine relist (ι := ℕ × ℕ) (t := ∑' n, t n) (fun p => l p.1 p.2) (fun p => r p.1 p.2)
    (fun p => lr _ _) (fun x hx => ?_) ?_ ?_
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (cov n hn)
    exact mem_iUnion.2 ⟨(n, i), hi⟩
  · have := st.tsum_le_tsum (fun n => (ht n).le) (halves (ε / 2)).summable
    rw [(halves (ε / 2)).tsum_eq] at this
    linarith
  · have s : Summable fun p : ℕ × ℕ => r p.1 p.2 - l p.1 p.2 :=
      (summable_prod_of_nonneg fun p => (sub_pos.2 (lr p.1 p.2)).le).2
        ⟨fun n => (sum n).summable, by simpa only [(sum _).tsum_eq] using st⟩
    have e := s.hasSum
    rwa [s.tsum_prod' fun n => (sum n).summable, tsum_congr fun n => (sum n).tsum_eq] at e

theorem sum_both {ι : Type*} {h : ι ⊕ ℕ → ℝ} {f : ι → ℝ} {g : ℕ → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (e : ∀ i, h (Sum.inl i) = f i) (e' : ∀ n, h (Sum.inr n) = g n) :
    HasSum h (a + b) := by
  rw [← funext e] at hf
  rw [← funext e'] at hg
  exact HasSum.sum hf hg

/-- Two sets that take no room take none together. -/
theorem noRoom_two {S T : Set ℝ} (hS : NoRoom S) (hT : NoRoom T) : NoRoom (S ∪ T) :=
  (noRoom_union (S := fun n => if n = 0 then S else T) fun n => by
    by_cases h : n = 0 <;> simp [h, hS, hT]).mono (union_subset
      (fun _ hx => mem_iUnion.2 ⟨0, by simpa using hx⟩) fun _ hx => mem_iUnion.2 ⟨1, by simpa using hx⟩)

/-- What takes no room contains no interval. -/
theorem NoRoom.no_interval {S : Set ℝ} (h : NoRoom S) {a b : ℝ} (ab : a < b) : ¬ Icc a b ⊆ S := by
  intro sub
  obtain ⟨l, r, lr, cov, t, ht, sum⟩ := h (b - a) (sub_pos.2 ab)
  rcases Lessons.RealLine.Compact.lengthCover ab l r lr fun x hx => mem_iUnion.1 (cov (sub hx))
    with no | lt
  · exact no sum.summable
  · rw [sum.tsum_eq] at lt
    exact lt_asymm lt ht

/-- The fractions lie everywhere, fit into a list, and take no room. -/
theorem fractions : Dense (range ((↑) : ℚ → ℝ)) ∧ (range ((↑) : ℚ → ℝ)).Countable ∧
    NoRoom (range ((↑) : ℚ → ℝ)) :=
  ⟨Rat.denseRange_cast, countable_range _, noRoom_of_list (countable_range _)⟩

/-! ### The decimals without the digit 7 -/

/-- The numbers from 0 to 1 that can be written as an infinite decimal `0.d₀d₁d₂…` without the
digit 7. -/
def no7 : Set ℝ := {x | ∃ d : ℕ → Fin 10, (∀ i, d i ≠ 7) ∧ Real.ofDigits d = x}

/-- The nine other digits. -/
abbrev Digit := {k : Fin 10 // k ≠ 7}

/-- The number that begins with the digits `d` and goes on with zeros. -/
noncomputable def start {n : ℕ} (d : Fin n → Digit) : ℝ :=
  ∑ i : Fin n, ((d i).1 : ℕ) * ((10 : ℝ) ^ ((i : ℕ) + 1))⁻¹

/-- The covers. For each `n` the `9 ^ n` intervals of the length `10 ^ (-n)`, with their ends, that
belong to the beginnings with `n` digits cover the set. Their total length is `(9 / 10) ^ n`, and
this becomes as small as we like. -/
theorem no7_covers (n : ℕ) : no7 ⊆ (⋃ d : Fin n → Digit, Icc (start d) (start d + (10 ^ n)⁻¹)) ∧
    Fintype.card (Fin n → Digit) = 9 ^ n ∧
    ∑ d : Fin n → Digit, (start d + ((10 : ℝ) ^ n)⁻¹ - start d) = (9 / 10) ^ n := by
  have card : Fintype.card (Fin n → Digit) = 9 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Digit = 9 by decide]
  refine ⟨?_, card, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    refine mem_iUnion.2 ⟨fun i => ⟨d i, hd i⟩, ?_⟩
    have e : start (fun i : Fin n => (⟨d i, hd i⟩ : Digit)) =
        ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i := by
      rw [start, ← Fin.sum_univ_eq_sum_range]
      simp [Real.ofDigitsTerm]
    have p : (0 : ℝ) < ((10 : ℝ) ^ n)⁻¹ := by positivity
    have a := Real.ofDigits_nonneg fun i => d (i + n)
    have b := Real.ofDigits_le_one fun i => d (i + n)
    rw [e, Real.ofDigits_eq_sum_add_ofDigits d n]
    push_cast
    constructor
    · linarith [mul_nonneg p.le a]
    · linarith [mul_le_of_le_one_right p.le b]
  · simp only [add_sub_cancel_left, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
    push_cast
    rw [div_pow, div_eq_mul_inv]

/-- The decimals without the digit 7 take no room, and they do not fit into a list. -/
theorem no7_room : NoRoom no7 ∧ ¬ no7.Countable := by
  constructor
  · intro ε he
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
      (show (9 / 10 : ℝ) < 1 by norm_num)
    obtain ⟨cov, -, len⟩ := no7_covers n
    have p : (0 : ℝ) < ((10 : ℝ) ^ n)⁻¹ := by positivity
    simp only [add_sub_cancel_left] at len
    -- each interval is made twice as long, and the list is filled up with short ones
    refine relist (ι := (Fin n → Digit) ⊕ ℕ) (t := 2 * (9 / 10) ^ n + ε / 4)
      (Sum.elim (fun d => start d - (10 ^ n)⁻¹ / 2) fun _ => 0)
      (Sum.elim (fun d => start d + (10 ^ n)⁻¹ + (10 ^ n)⁻¹ / 2)
        fun k => ε / 4 / 2 * (1 / 2) ^ k) ?_ (fun x hx => ?_) (by linarith) ?_
    · rintro (d | k)
      · simp only [Sum.elim_inl]; linarith
      · simp only [Sum.elim_inr]; positivity
    · obtain ⟨d, h1, h2⟩ := mem_iUnion.1 (cov hx)
      exact mem_iUnion.2 ⟨Sum.inl d, by simp only [Sum.elim_inl]; constructor <;> linarith⟩
    · have s1 : HasSum (fun _ : Fin n → Digit => 2 * ((10 : ℝ) ^ n)⁻¹) (2 * (9 / 10) ^ n) := by
        rw [← len, Finset.mul_sum]
        exact hasSum_fintype _
      refine sum_both s1 (halves (ε / 4)) (fun d => ?_) fun k => ?_
      · simp only [Sum.elim_inl]; ring
      · simp only [Sum.elim_inr, sub_zero]
  · intro c
    -- already those with the digits 0 and 1 do not fit into a list
    let f : (ℕ → Bool) → ℝ := fun b => Real.ofDigits fun i => if b i then (1 : Fin 10) else 0
    have e : ∀ b, f b = (1 / 10 : ℝ) * Cardinal.cantorFunction (1 / 10) b := by
      intro b
      simp only [f, Real.ofDigits, Cardinal.cantorFunction]
      rw [← tsum_mul_left]
      refine tsum_congr fun i => ?_
      cases h : b i
      · simp [Real.ofDigitsTerm, Cardinal.cantorFunctionAux, h]
      · simp [Real.ofDigitsTerm, Cardinal.cantorFunctionAux, h, pow_succ, mul_comm]
    have inj : Function.Injective f := fun a b h => by
      rw [e, e] at h
      exact Cardinal.cantorFunction_injective (by norm_num) (by norm_num)
        (mul_left_cancel₀ (by norm_num) h)
    have : (range f).Countable := c.mono (by
      rintro _ ⟨b, rfl⟩
      refine ⟨_, fun i => ?_, rfl⟩
      by_cases h : b i <;> simp [h])
    have : Countable (range f) := this.to_subtype
    have : Countable (ℕ → Bool) := (Equiv.ofInjective f inj).countable_iff.2 this
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hg fun i => !g i i
    simpa using congrFun hn n

open MeasureTheory in
/-- The die with ten sides. If all ten digits are equally likely and the throws do not influence each
other, then the chance that 7 does not come in the first `n` throws is `(9 / 10) ^ n`, and the chance
that it never comes is 0. Yet it is possible that it never comes. -/
theorem die : ∃ P : Measure (ℕ → Fin 10), IsProbabilityMeasure P ∧
    (∀ (s : Finset ℕ) (d : ℕ → Fin 10), P {w | ∀ i ∈ s, w i = d i} = (1 / 10) ^ s.card) ∧
    (∀ n : ℕ, P {w | ∀ i < n, w i ≠ 7} = (9 / 10) ^ n) ∧
    P {w | ∀ i, w i ≠ 7} = 0 ∧ {w : ℕ → Fin 10 | ∀ i, w i ≠ 7}.Nonempty := by
  let μ : Measure (Fin 10) := ProbabilityTheory.uniformOn univ
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have one : ∀ d : Fin 10, μ {d} = 1 / 10 := by
    intro d
    simp [μ, ProbabilityTheory.uniformOn_univ]
  have seven : μ {k | k ≠ 7} = 9 / 10 := by
    have : Measure.count {k : Fin 10 | k ≠ 7} = 9 := by
      rw [show {k : Fin 10 | k ≠ 7} = ((Finset.univ.erase 7 : Finset (Fin 10)) : Set (Fin 10)) by
        ext k; simp, Measure.count_apply_finset]
      rfl
    simp only [μ, ProbabilityTheory.uniformOn_univ, this]
    simp
  have first : ∀ n : ℕ, Measure.infinitePi (fun _ : ℕ => μ) {w | ∀ i < n, w i ≠ 7} =
      (9 / 10) ^ n := by
    intro n
    have e : {w : ℕ → Fin 10 | ∀ i < n, w i ≠ 7} =
        Set.pi (Finset.range n) fun _ => {k | k ≠ 7} := by ext w; simp [Set.mem_pi]
    rw [e, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete]
    simp [seven]
  refine ⟨Measure.infinitePi fun _ => μ, inferInstance, fun s d => ?_, first, ?_, fun _ => 0,
    fun _ => show (0 : Fin 10) ≠ 7 by decide⟩
  · have e : {w : ℕ → Fin 10 | ∀ i ∈ s, w i = d i} = Set.pi s fun i => {d i} := by
      ext w; simp [Set.mem_pi]
    rw [e, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete]
    simp [one]
  · refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (9 / 10 : ENNReal) < 1 from ?_)) fun n => ?_) zero_le
    · rw [ENNReal.div_lt_iff (by simp) (by simp)]
      norm_num
    · rw [← first n]
      exact measure_mono fun w hw i _ => hw i

/-! ### The rain -/

/-- The dry points: those from 0 to 1 that are under some umbrella. -/
def dry (q : ℕ → ℝ) : Set ℝ := {x | x ∈ Icc (0 : ℝ) 1 ∧ ∃ n, x ∈ Claim10.umbrella q n}

/-- The first note of `room`. For the umbrellas of the reading, over any list of the fractions from 0
to 1: the wet points contain no interval, the dry ones contain one, and neither of the two sets
takes no room. -/
theorem rain (q : ℕ → ℝ) (hq : Claim10.ListsFractions q) :
    (∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ Claim14.wet q) ∧ (∃ a b : ℝ, a < b ∧ Icc a b ⊆ dry q) ∧
    ¬ NoRoom (Claim14.wet q) ∧ ¬ NoRoom (dry q) := by
  have dr : ∃ a b : ℝ, a < b ∧ Icc a b ⊆ dry q := by
    obtain ⟨n, hn⟩ : (1 / 2 : ℝ) ∈ range q := by
      rw [show range q = _ from hq]
      exact ⟨by norm_num, 1 / 2, by norm_num⟩
    have w := Claim10.width_pos n
    refine ⟨1 / 2, 1 / 2 + min (Claim10.width n / 4) (1 / 2), ?_, fun x hx => ?_⟩
    · linarith [lt_min (show 0 < Claim10.width n / 4 by linarith) one_half_pos]
    · have h1 := min_le_left (Claim10.width n / 4) (1 / 2)
      have h2 := min_le_right (Claim10.width n / 4) (1 / 2)
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, n, ?_⟩
      rw [Claim10.umbrella, hn]
      constructor <;> linarith [hx.1, hx.2]
  refine ⟨(Claim14.certificate q hq).1, dr, fun h => ?_, fun h => ?_⟩
  · -- short intervals over the wet points and the umbrellas would cover the metre
    obtain ⟨l, r, lr, cov, t, ht, sum⟩ := h (1 / 2) one_half_pos
    have w := Claim10.width_pos
    let L : ℕ ⊕ ℕ → ℝ := Sum.elim l fun n => q n - Claim10.width n / 2
    let R : ℕ ⊕ ℕ → ℝ := Sum.elim r fun n => q n + Claim10.width n / 2
    have total : HasSum (fun i => R i - L i) (t + 2 / 1000) :=
      sum_both sum Claim10.width_sum (fun _ => rfl) fun n => by
        simp only [L, R, Sum.elim_inr]; ring
    rcases Lessons.RealLine.Compact.lengthCover zero_lt_one L R (by
        rintro (n | n)
        · exact lr n
        · simp only [L, R, Sum.elim_inr]; linarith [w n]) (fun x hx => by
        by_cases d : ∃ n, x ∈ Claim10.umbrella q n
        · exact ⟨Sum.inr d.choose, d.choose_spec⟩
        · obtain ⟨n, hn⟩ := mem_iUnion.1 (cov ⟨hx, not_exists.1 d⟩)
          exact ⟨Sum.inl n, hn⟩) with no | lt
    · exact no total.summable
    · rw [total.tsum_eq] at lt
      linarith
  · obtain ⟨a, b, ab, sub⟩ := dr
    exact h.no_interval ab sub

/-! ### The rules -/

/-- The rules for a measure `m` of the sets of a family `M`: intervals with and without their ends
belong to `M` and have their length, and the measures of a list of sets of `M` without common points
add up, if their union belongs to `M` too. Values are not negative, and may be infinite. -/
structure Rules (M : Set (Set ℝ)) (m : Set ℝ → ENNReal) : Prop where
  closed : ∀ a b, a ≤ b → Icc a b ∈ M ∧ m (Icc a b) = ENNReal.ofReal (b - a)
  opened : ∀ a b, a ≤ b → Ioo a b ∈ M ∧ m (Ioo a b) = ENNReal.ofReal (b - a)
  list : ∀ S : ℕ → Set ℝ, (∀ n, S n ∈ M) → Pairwise (fun i j => Disjoint (S i) (S j)) →
    (⋃ n, S n) ∈ M → m (⋃ n, S n) = ∑' n, m (S n)

/-- What the rules imply. The empty set has the measure 0; so the rule for two sets follows from the
rule for lists; and a set that fits into a list has the measure 0, the fractions from 0 to 1 for
instance, if it can be measured at all. Shifting is not needed for this. -/
theorem rules_imply {M : Set (Set ℝ)} {m : Set ℝ → ENNReal} (h : Rules M m) :
    m ∅ = 0 ∧
    (∀ S T, S ∈ M → T ∈ M → S ∪ T ∈ M → Disjoint S T → m (S ∪ T) = m S + m T) ∧
    (∀ S ∈ M, S.Countable → m S = 0) ∧
    ({x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ∃ r : ℚ, (r : ℝ) = x} ∈ M →
      m {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ∃ r : ℚ, (r : ℝ) = x} = 0) := by
  have e0 : m ∅ = 0 := by simpa using (h.opened 0 0 le_rfl).2
  have em : ∅ ∈ M := by simpa using (h.opened 0 0 le_rfl).1
  have cnt : ∀ S ∈ M, S.Countable → m S = 0 := by
    intro S hS c
    obtain ⟨f, hf⟩ := countable_iff_exists_injOn.1 c
    let P : ℕ → Set ℝ := fun n => {x | x ∈ S ∧ f x = n}
    have sub : ∀ n, (P n).Subsingleton := fun n x hx y hy => hf hx.1 hy.1 (hx.2.trans hy.2.symm)
    have each : ∀ n, P n ∈ M ∧ m (P n) = 0 := by
      intro n
      rcases (sub n).eq_empty_or_singleton with e | ⟨x, e⟩ <;> rw [e]
      · exact ⟨em, e0⟩
      · simpa using h.closed x x le_rfl
    have un : (⋃ n, P n) = S := by
      ext x
      simp [P]
    have := h.list P (fun n => (each n).1) (fun i j ij => disjoint_left.2 fun x hx hy =>
      ij (hx.2.symm.trans hy.2)) (un ▸ hS)
    rw [un] at this
    simp [this, (each _).2]
  refine ⟨e0, fun S T hS hT hU d => ?_, cnt, fun hF => cnt _ hF
    ((countable_range ((↑) : ℚ → ℝ)).mono fun x hx => hx.2)⟩
  let P : ℕ → Set ℝ := fun n => if n = 0 then S else if n = 1 then T else ∅
  have un : (⋃ n, P n) = S ∪ T := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      by_cases h0 : n = 0
      · exact Or.inl (by simpa [P, h0] using hn)
      · by_cases h1 : n = 1
        · exact Or.inr (by simpa [P, h1] using hn)
        · simp [P, h0, h1] at hn
    · rintro (hx | hx)
      · exact mem_iUnion.2 ⟨0, by simpa [P] using hx⟩
      · exact mem_iUnion.2 ⟨1, by simpa [P] using hx⟩
  have := h.list P (fun n => by
      by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [P, h0, h1, hS, hT, em]) (by
      intro i j ij
      by_cases i0 : i = 0 <;> by_cases i1 : i = 1 <;> by_cases j0 : j = 0 <;>
        by_cases j1 : j = 1 <;> simp_all [P, d.symm]) (un ▸ hU)
  rw [un, tsum_eq_sum (s := {0, 1}) (fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [P, hn.1, hn.2, e0])] at this
  simpa [P] using this

open MeasureTheory in
/-- The rules can be met: Lebesgue's measure on the measurable sets obeys them, and there shifted sets
have the same measure, and the fractions can be measured. -/
theorem rules_met : Rules {S | MeasurableSet S} volume ∧
    (∀ (S : Set ℝ) (c : ℝ), volume ((fun x => c + x) '' S) = volume S) ∧
    MeasurableSet {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ∃ r : ℚ, (r : ℝ) = x} :=
  ⟨⟨fun a b _ => ⟨measurableSet_Icc (a := a) (b := b), Real.volume_Icc⟩, fun a b _ =>
    ⟨measurableSet_Ioo (a := a) (b := b), Real.volume_Ioo⟩, fun _ hS d _ => measure_iUnion d hS⟩, fun S c => by
      rw [image_add_left, measure_preimage_add],
    ((countable_range ((↑) : ℚ → ℝ)).mono (show {x : ℝ | _ ∧ _} ⊆ _ from
      fun _ hx => hx.2)).measurableSet⟩

end Arche.Developments.SixPromises.Assignments
