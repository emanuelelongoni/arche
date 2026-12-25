import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.foundations.order-divides-group-order.circles`. The
identity `e` is `1` in a group that is written with multiplication. The points `1, 2, 3` that a permutation
moves are `0, 1, 2` here, and in a product of two permutations the right factor acts first. -/

set_option autoImplicit false

namespace Arche.Drills.Items.Circles

/-! ### Walks and circles -/

/-- What one meets on the walk `x, f x, f (f x), …`. If the walk comes back to `x`, this is the circle of
`x`. -/
def walk {X : Type*} (f : X → X) (x : X) : Set X := {y | ∃ k : ℕ, f^[k] x = y}

/-- The element `x` lies on a circle: after one or more steps the walk from `x` is back at `x`. -/
def OnCircle {X : Type*} (f : X → X) (x : X) : Prop := ∃ k : ℕ, 0 < k ∧ f^[k] x = x

/-- The set of all walks. Where every element lies on a circle, it is the set of the circles. -/
def circles {X : Type*} (f : X → X) : Set (Set X) := Set.range (walk f)

/-- If the walks are the classes of an equivalence relation, there are as many walks as classes. -/
theorem ncard_circles {X : Type*} {f : X → X} (r : Setoid X) (h : ∀ x y, y ∈ walk f x ↔ r x y) :
    (circles f).ncard = Nat.card (Quotient r) := by
  have eq : ∀ x y, walk f x = walk f y ↔ r x y := fun x y => by
    constructor
    · intro e
      rw [← h, e, h]
    · intro e
      ext z
      rw [h, h]
      exact ⟨r.trans (r.symm e), r.trans e⟩
  let F : Quotient r → Set X := Quotient.lift (walk f) fun x y e => (eq x y).2 e
  have inj : Function.Injective F := by
    rintro ⟨x⟩ ⟨y⟩ e
    exact Quotient.sound ((eq x y).1 e)
  have ran : circles f = Set.range F := (Set.range_quotient_lift _).symm
  rw [ran, ← Nat.card_coe_set_eq, Nat.card_range_of_injective inj]

/-- A walk in a finite set on which `f` is injective comes back. -/
theorem onCircle_of_injective {X : Type*} [Finite X] {f : X → X} (h : Function.Injective f) (x : X) :
    OnCircle f x := h.mem_periodicPts x

section Group

variable {G : Type*} [Group G]

/-- The circle of `x` under multiplication from the left consists of the products `gⁱx`. -/
@[to_additive mem_walk_add_left /-- The circle of `x` under addition from the left consists of the sums `i • g + x`. -/]
theorem mem_walk_left [Finite G] (g x y : G) :
    y ∈ walk (fun z => g * z) x ↔ y * x⁻¹ ∈ Subgroup.zpowers g := by
  rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
  exact exists_congr fun k => by rw [mul_left_iterate, eq_mul_inv_iff_mul_eq]

/-- The circle of `x` under multiplication from the right consists of the products `xgⁱ`. -/
theorem mem_walk_right [Finite G] (g x y : G) :
    y ∈ walk (fun z => z * g) x ↔ x⁻¹ * y ∈ Subgroup.zpowers g := by
  rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
  exact exists_congr fun k => by rw [mul_right_iterate, eq_inv_mul_iff_mul_eq]

/-- In a finite group each circle of `x ↦ gx` has as many elements as the order of `g` says. -/
@[to_additive ncard_walk_add_left /-- In a finite group each circle of `x ↦ g + x` has as many elements as the order of `g`
says. -/]
theorem ncard_walk_left [Finite G] (g x : G) : (walk (fun z => g * z) x).ncard = orderOf g := by
  have : walk (fun z => g * z) x = (fun z => z * x) '' (Subgroup.zpowers g : Set G) := by
    ext y
    rw [mem_walk_left]
    exact ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨z, h, rfl⟩; simpa using h⟩
  rw [this, Set.ncard_image_of_injective _ (mul_left_injective x), ← Nat.card_zpowers,
    ← Nat.card_coe_set_eq]
  rfl

/-- In a finite group each circle of `x ↦ xg` has as many elements as the order of `g` says. -/
theorem ncard_walk_right [Finite G] (g x : G) : (walk (fun z => z * g) x).ncard = orderOf g := by
  have : walk (fun z => z * g) x = (fun z => x * z) '' (Subgroup.zpowers g : Set G) := by
    ext y
    rw [mem_walk_right]
    exact ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨z, h, rfl⟩; simpa using h⟩
  rw [this, Set.ncard_image_of_injective _ (mul_right_injective x), ← Nat.card_zpowers,
    ← Nat.card_coe_set_eq]
  rfl

/-- The number of circles of `x ↦ gx` times the order of `g` is the number of elements. -/
@[to_additive /-- The number of circles of `x ↦ g + x` times the order of `g` is the number of
elements. -/]
theorem circles_left_mul [Finite G] (g : G) :
    (circles fun z => g * z).ncard * orderOf g = Nat.card G := by
  rw [ncard_circles (QuotientGroup.rightRel (Subgroup.zpowers g)) fun x y => by
      rw [mem_walk_left, QuotientGroup.rightRel_apply],
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _), ← Nat.card_zpowers]
  exact (Subgroup.zpowers g).index_mul_card

/-- The number of circles of `x ↦ xg` times the order of `g` is the number of elements. -/
theorem circles_right_mul [Finite G] (g : G) :
    (circles fun z => z * g).ncard * orderOf g = Nat.card G := by
  rw [ncard_circles (QuotientGroup.leftRel (Subgroup.zpowers g)) fun x y => by
      rw [mem_walk_right, QuotientGroup.leftRel_apply], ← Nat.card_zpowers]
  exact (Subgroup.zpowers g).index_mul_card

end Group

/-! ### How many circles? -/

/-- Drill `dev.grp.foundations.order-divides-group-order.circles/count-the-circles`. Adding `10` modulo `25`
gives `5` circles, adding `6` modulo `14` gives `2`, multiplying by `4` gives `4` circles in the group of the
residues with an inverse modulo `15`, which are the eight residues of the question, and an element of order
`5` gives `12` circles in every group with `60` elements. There is such a group with such an element. In
every finite group every element lies on a circle, each circle has as many elements as the order of `g`
says, and the number of circles is the number of elements divided by this order. The orders are those of the
explanation. -/
theorem count_the_circles :
    ((circles fun x : ZMod 25 => 10 + x).ncard = 5 ∧ (circles fun x : ZMod 14 => 6 + x).ncard = 2 ∧
      (∀ g : (ZMod 15)ˣ, (g : ZMod 15) = 4 → (circles fun x : (ZMod 15)ˣ => g * x).ncard = 4) ∧
      (∀ (G : Type*) [Group G] (g : G), Nat.card G = 60 → orderOf g = 5 →
        (circles fun x : G => g * x).ncard = 12)) ∧
    ((∀ x : ZMod 15, x ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset (ZMod 15)) ↔ IsUnit x) ∧
      (∃ g : (ZMod 15)ˣ, (g : ZMod 15) = 4) ∧
      Nat.card (ZMod 60) = 60 ∧ ∃ g : ZMod 60, addOrderOf g = 5) ∧
    (∀ (G : Type*) [Group G] [Finite G] (g : G),
      (∀ x : G, OnCircle (fun z => g * z) x ∧ (walk (fun z => g * z) x).ncard = orderOf g) ∧
      (circles fun x : G => g * x).ncard = Nat.card G / orderOf g) ∧
    (addOrderOf (10 : ZMod 25) = 5 ∧ addOrderOf (6 : ZMod 14) = 7 ∧ (4 : ZMod 15) * 4 = 1 ∧
      (∀ g : (ZMod 15)ˣ, (g : ZMod 15) = 4 → orderOf g = 2) ∧ Nat.card (ZMod 15)ˣ = 8) := by
  have o1 : addOrderOf (10 : ZMod 25) = 5 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact addOrderOf_eq_prime (by decide) (by decide)
  have o2 : addOrderOf (6 : ZMod 14) = 7 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact addOrderOf_eq_prime (by decide) (by decide)
  have o3 : ∀ g : (ZMod 15)ˣ, (g : ZMod 15) = 4 → orderOf g = 2 := fun g hg => by
    refine orderOf_eq_prime (Units.ext ?_) fun h => ?_
    · rw [Units.val_pow_eq_pow_val, hg]; decide
    · rw [h] at hg; exact absurd hg (by decide)
  have c15 : Nat.card (ZMod 15)ˣ = 8 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  refine ⟨⟨?_, ?_, fun g hg => ?_, fun G _ g hG hg => ?_⟩,
    ⟨by simp only [isUnit_iff_exists_inv]; decide, ⟨⟨4, 4, by decide, by decide⟩, rfl⟩,
      Nat.card_zmod 60, 12, ?_⟩,
    fun G _ _ g => ⟨fun x => ⟨onCircle_of_injective (mul_right_injective g) x, ncard_walk_left g x⟩, ?_⟩,
    o1, o2, by decide, o3, c15⟩
  · have := circles_left_add (10 : ZMod 25)
    rw [o1, Nat.card_zmod] at this
    omega
  · have := circles_left_add (6 : ZMod 14)
    rw [o2, Nat.card_zmod] at this
    omega
  · have := circles_left_mul g
    rw [o3 g hg, c15] at this
    omega
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have := circles_left_mul g
    rw [hg, hG] at this
    omega
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact addOrderOf_eq_prime (by decide) (by decide)
  · rw [← circles_left_mul g, Nat.mul_div_cancel _ (orderOf_pos g)]

/-- If two steps lead back to `x`, the walk from `x` meets `x` and `f x` only. -/
theorem walk_of_two {X : Type*} {f : X → X} {x : X} (h : f (f x) = x) : walk f x = {x, f x} := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | e
      · rw [e]; exact Or.inr rfl
      · rw [Set.mem_singleton_iff.1 e, h]; exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- If `gg = e`, the circles of `x` are `{x, gx}` and `{x, xg}`. -/
theorem walks_of_involution {G : Type*} [Group G] {g : G} (h : g * g = 1) (x : G) :
    walk (fun z => g * z) x = {x, g * x} ∧ walk (fun z => z * g) x = {x, x * g} :=
  ⟨walk_of_two (by rw [← mul_assoc, h, one_mul]), walk_of_two (by rw [mul_assoc, h, mul_one])⟩

/-- If `gg = e`, then `x` has the same circle on both sides exactly when it commutes with `g`. -/
theorem same_circle_iff {G : Type*} [Group G] {g : G} (h : g * g = 1) (x : G) :
    walk (fun z => g * z) x = walk (fun z => z * g) x ↔ g * x = x * g := by
  rw [(walks_of_involution h x).1, (walks_of_involution h x).2]
  constructor
  · intro e
    have m : g * x ∈ ({x, x * g} : Set G) := e ▸ Or.inr rfl
    rcases m with m | m
    · obtain rfl : g = 1 := mul_eq_right.1 m
      rw [one_mul, mul_one]
    · exact m
  · intro e
    rw [e]

/-- The powers of `(1 2 3)` are `e`, `(1 2 3)` and its square. -/
theorem mem_three (h : Equiv.Perm (Fin 3)) :
    h ∈ Subgroup.zpowers c[(0 : Fin 3), 1, 2] ↔ h = 1 ∨ h = c[0, 1, 2] ∨ h = c[0, 1, 2] ^ 2 := by
  rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ]
      rcases ih with e | e | e <;> rw [e] <;> decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Drill `dev.grp.foundations.order-divides-group-order.circles/from-the-left-and-from-the-right`. In every
finite group and for every `g` all circles of `x ↦ gx` and of `x ↦ xg` have as many elements as the order of
`g` says, there are equally many in both pictures, and the circle of `e` consists of the powers of `g` in
both. An element need not have the same circle in both: for `a = (1 2)` and `c = (1 2 3)` the circle of `c`
is `{c, ac}` in one picture and `{c, ca}` in the other, and `ac ≠ ca`. The last two parts belong to the note.
If `gg = e`, an element has the same circle in both pictures exactly when it commutes with `g`. In general it
may have the same circle and not commute: so it is for `a` and the circles of `c`. -/
theorem from_the_left_and_from_the_right :
    (∀ (G : Type*) [Group G] [Finite G] (g : G),
      (∀ x : G, OnCircle (fun z => g * z) x ∧ OnCircle (fun z => z * g) x) ∧
      (∀ x : G, (walk (fun z => g * z) x).ncard = orderOf g ∧
        (walk (fun z => z * g) x).ncard = orderOf g) ∧
      (circles fun z => g * z).ncard = (circles fun z => z * g).ncard ∧
      walk (fun z => g * z) 1 = walk (fun z => z * g) 1 ∧
      walk (fun z => g * z) 1 = {y | ∃ i : ℤ, g ^ i = y} ∧
      (∀ (x : G) (i : ℕ), (g ^ i * x = x ↔ g ^ i = 1) ∧ (x * g ^ i = x ↔ g ^ i = 1))) ∧
    (∃ a c : Equiv.Perm (Fin 3), a = Equiv.swap 0 1 ∧ c = c[0, 1, 2] ∧
      walk (fun z => a * z) c = {c, a * c} ∧ walk (fun z => z * a) c = {c, c * a} ∧
      a * c ≠ c * a ∧ walk (fun z => a * z) c ≠ walk (fun z => z * a) c ∧
      walk (fun z => c * z) a = walk (fun z => z * c) a) ∧
    (∀ (G : Type*) [Group G] (g x : G), g * g = 1 →
      (walk (fun z => g * z) x = walk (fun z => z * g) x ↔ g * x = x * g)) := by
  refine ⟨fun G _ _ g => ⟨fun x => ⟨onCircle_of_injective (mul_right_injective g) x,
      onCircle_of_injective (mul_left_injective g) x⟩,
    fun x => ⟨ncard_walk_left g x, ncard_walk_right g x⟩, ?_, ?_, ?_,
    fun x i => ⟨mul_eq_right, mul_eq_left⟩⟩, ⟨_, _, rfl, rfl, ?_, ?_, by decide, ?_, ?_⟩,
    fun G _ g x h => same_circle_iff h x⟩
  · exact Nat.eq_of_mul_eq_mul_right (orderOf_pos g) ((circles_left_mul g).trans (circles_right_mul g).symm)
  · ext y
    rw [mem_walk_left, mem_walk_right, inv_one, mul_one, one_mul]
  · ext y
    rw [mem_walk_left, inv_one, mul_one]
    exact Subgroup.mem_zpowers_iff
  · exact (walks_of_involution (by decide) _).1
  · exact (walks_of_involution (by decide) _).2
  · rw [Ne, same_circle_iff (by decide)]
    decide
  · ext y
    rw [mem_walk_left, mem_walk_right, mem_three, mem_three]
    revert y
    decide

/-! ### Circles or tails? -/

/-- In a finite set every element lies on a circle of the arrows `x ↦ f x` exactly when at each element
exactly one arrow ends. -/
theorem all_onCircle_iff {X : Type*} [Finite X] (f : X → X) :
    (∀ x, OnCircle f x) ↔ ∀ y, ∃! x, f x = y := by
  rw [← Function.bijective_iff_existsUnique]
  refine ⟨fun h => Finite.surjective_iff_bijective.1 fun x => ?_, fun h => onCircle_of_injective h.1⟩
  obtain ⟨k, hk, hx⟩ := h x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Function.iterate_succ_apply'] at hx
  exact ⟨f^[m] x, hx⟩

/-- An element at which no arrow ends lies on no circle. -/
theorem not_onCircle {X : Type*} {f : X → X} {x : X} (h : ∀ y, f y ≠ x) : ¬ OnCircle f x := by
  rintro ⟨k, hk, hx⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Function.iterate_succ_apply'] at hx
  exact h _ hx

/-- Drill `dev.grp.foundations.order-divides-group-order.circles/only-circles`. Modulo `10` every residue
lies on a circle for the rules `3x`, `x + 4` and `7 - x`, and not for `4x` and `x²`. In a finite set every
element lies on a circle exactly when at each element exactly one arrow ends. The rest are the reasons of
the explanation: the rules that undo the three, that `4x` sends `0` and `5` to `0` and nothing to `5` or `1`,
that `1` and `9` have the same square and `2` is no square, so that `5`, `1` and `2` are on no circle there,
and the two circles of `3x`, of `0` alone and of `1, 3, 9, 7`. -/
theorem only_circles :
    ((∀ x : ZMod 10, OnCircle (fun x => 3 * x) x) ∧ ¬ (∀ x : ZMod 10, OnCircle (fun x => 4 * x) x) ∧
      (∀ x : ZMod 10, OnCircle (fun x => x + 4) x) ∧ ¬ (∀ x : ZMod 10, OnCircle (fun x => x ^ 2) x) ∧
      (∀ x : ZMod 10, OnCircle (fun x => 7 - x) x)) ∧
    (∀ (X : Type*) [Finite X] (f : X → X), (∀ x, OnCircle f x) ↔ ∀ y, ∃! x, f x = y) ∧
    ((3 * 7 = 21 ∧ (21 : ZMod 10) = 1) ∧ (∀ x : ZMod 10, 7 * (3 * x) = x ∧ 3 * (7 * x) = x) ∧
      (∀ x : ZMod 10, x + 4 - 4 = x ∧ x - 4 + 4 = x) ∧ ∀ x : ZMod 10, 7 - (7 - x) = x) ∧
    ((∀ x : ZMod 10, 4 * x = 0 ↔ x = 0 ∨ x = 5) ∧ (∀ x : ZMod 10, 4 * x ≠ 5 ∧ 4 * x ≠ 1) ∧
      (1 : ZMod 10) ^ 2 = 9 ^ 2 ∧ (∀ x : ZMod 10, x ^ 2 ≠ 2) ∧
      ¬ OnCircle (fun x : ZMod 10 => 4 * x) 5 ∧ ¬ OnCircle (fun x : ZMod 10 => 4 * x) 1 ∧
      ¬ OnCircle (fun x : ZMod 10 => x ^ 2) 2) ∧
    ((3 : ZMod 10) * 0 = 0 ∧ (3 : ZMod 10) * 1 = 3 ∧ (3 : ZMod 10) * 3 = 9 ∧ (3 : ZMod 10) * 9 = 7 ∧
      (3 : ZMod 10) * 7 = 1) := by
  have n5 : ¬ OnCircle (fun x : ZMod 10 => 4 * x) 5 := not_onCircle (by decide)
  have n2 : ¬ OnCircle (fun x : ZMod 10 => x ^ 2) 2 := not_onCircle (by decide)
  exact ⟨⟨onCircle_of_injective (by decide), fun h => n5 (h 5), onCircle_of_injective (by decide),
      fun h => n2 (h 2), onCircle_of_injective (by decide)⟩, fun X _ f => all_onCircle_iff f,
    by decide, ⟨by decide, by decide, by decide, by decide, n5, not_onCircle (by decide), n2⟩, by decide⟩

/-! ### Large powers -/

/-- Drill `dev.grp.foundations.order-divides-group-order.circles/three-remainders`. The three remainders are
`1`, `11` and `12`. The residues with an inverse for multiplication are `1, …, 10` modulo `11`, the six
listed modulo `14`, and the twelve other than `0` modulo `13`, and in every finite group the power of an
element with the number of elements as exponent is `e`. The rest are the steps of the explanation. -/
theorem three_remainders :
    (2 ^ 50 % 11 = 1 ∧ 5 ^ 20 % 14 = 11 ∧ 10 ^ 21 % 13 = 12) ∧
    (∀ (G : Type*) [Group G] [Finite G] (g : G), g ^ Nat.card G = 1) ∧
    ((∀ x : ZMod 11, (∃ y, x * y = 1) ↔ x ≠ 0) ∧
      (Finset.univ.filter fun x : ZMod 14 => ∃ y, x * y = 1) = {1, 3, 5, 9, 11, 13} ∧
      (∀ x : ZMod 13, (∃ y, x * y = 1) ↔ x ≠ 0) ∧
      Nat.card (ZMod 11)ˣ = 10 ∧ Nat.card (ZMod 14)ˣ = 6 ∧ Nat.card (ZMod 13)ˣ = 12) ∧
    (((2 : ZMod 11) ^ 10 = 1 ∧ (2 : ZMod 11) ^ 50 = (2 ^ 10) ^ 5) ∧
      ((5 : ZMod 14) ^ 6 = 1 ∧ 20 = 3 * 6 + 2 ∧ (5 : ZMod 14) ^ 20 = 25 ∧ (25 : ZMod 14) = 11) ∧
      ((10 : ZMod 13) ^ 12 = 1 ∧ (10 : ZMod 13) ^ 21 = 10 ^ 9 ∧ (10 : ZMod 13) = -3 ∧
        (27 : ZMod 13) = 1 ∧ (10 : ZMod 13) ^ 9 = -(3 ^ 3) ^ 3 ∧ -((3 : ZMod 13) ^ 3) ^ 3 = -1 ∧
        (-1 : ZMod 13) = 12)) := by
  have t : (5 : ZMod 14) ^ 6 = 1 := by decide
  have s : (10 : ZMod 13) ^ 12 = 1 := by decide
  refine ⟨by norm_num, fun G _ _ g => pow_card_eq_one', ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩,
    ⟨by decide, by rw [← pow_mul]⟩, ⟨t, by norm_num, ?_, by decide⟩,
    s, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  · rw [show 20 = 6 * 3 + 2 from rfl, pow_add, pow_mul, t]; decide
  · rw [show 21 = 12 + 9 from rfl, pow_add, s, one_mul]

/-! ### Two facts, one order -/

/-- Drill `dev.grp.foundations.order-divides-group-order.circles/orders-from-size-and-equation`. In every
group with the given number of elements every `g ≠ e` with the given equation has the order `5`, `17`, `3`
and `7`. The order divides the number of elements and exactly those `k` with `gᵏ = e`, and it is `1` only for
`e`. In each line there are such a group and such a `g`, the residues modulo `35`, `17`, `9` and `28` under
addition with `7`, `1`, `3` and `4`. -/
theorem orders_from_size_and_equation :
    (∀ (G : Type*) [Group G] (g : G), g ≠ 1 →
      (Nat.card G = 35 → g ^ 10 = 1 → orderOf g = 5) ∧ (Nat.card G = 17 → orderOf g = 17) ∧
      (Nat.card G = 9 → g ^ 6 = 1 → orderOf g = 3) ∧ (Nat.card G = 28 → g ^ 49 = 1 → orderOf g = 7)) ∧
    (∀ (G : Type*) [Group G] (g : G), orderOf g ∣ Nat.card G ∧ (∀ k : ℕ, orderOf g ∣ k ↔ g ^ k = 1) ∧
      (orderOf g = 1 ↔ g = 1)) ∧
    ((Nat.card (ZMod 35) = 35 ∧ (7 : ZMod 35) ≠ 0 ∧ 10 • (7 : ZMod 35) = 0) ∧
      (Nat.card (ZMod 17) = 17 ∧ (1 : ZMod 17) ≠ 0) ∧
      (Nat.card (ZMod 9) = 9 ∧ (3 : ZMod 9) ≠ 0 ∧ 6 • (3 : ZMod 9) = 0) ∧
      (Nat.card (ZMod 28) = 28 ∧ (4 : ZMod 28) ≠ 0 ∧ 49 • (4 : ZMod 28) = 0)) := by
  have prime : ∀ {n p : ℕ}, p.Prime → n ∣ p → n ≠ 1 → n = p := fun hp h h1 =>
    ((Nat.dvd_prime hp).1 h).resolve_left h1
  refine ⟨fun G _ g hg => ?_, fun G _ g => ⟨orderOf_dvd_natCard g, fun k => orderOf_dvd_iff_pow_eq_one,
    orderOf_eq_one_iff⟩, ⟨Nat.card_zmod _, by decide, by decide⟩, ⟨Nat.card_zmod _, by decide⟩,
    ⟨Nat.card_zmod _, by decide, by decide⟩, ⟨Nat.card_zmod _, by decide, by decide⟩⟩
  have h1 : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.1 h)
  have hd := orderOf_dvd_natCard g
  refine ⟨fun hG h => ?_, fun hG => ?_, fun hG h => ?_, fun hG h => ?_⟩ <;> rw [hG] at hd
  · exact prime (by norm_num) (Nat.dvd_gcd hd (orderOf_dvd_of_pow_eq_one h)) h1
  · exact prime (by norm_num) hd h1
  · exact prime (by norm_num) (Nat.dvd_gcd hd (orderOf_dvd_of_pow_eq_one h)) h1
  · exact prime (by norm_num) (Nat.dvd_gcd hd (orderOf_dvd_of_pow_eq_one h)) h1

/-! ### What the size says -/

/-- Drill `dev.grp.foundations.order-divides-group-order.circles/twelve-elements`. In every group with
exactly `12` elements no element has the order `5`, `g¹² = e` for every `g`, and every element except `e` has
an order greater than `1`. The pairs of a residue modulo `2` and a residue modulo `6` are a group with `12`
elements, in which `6(x, y) = 0` for every pair, so every order divides `6`, and there is no element of order
`12` or of order `4`. -/
theorem twelve_elements :
    (∀ (G : Type*) [Group G], Nat.card G = 12 →
      (¬ ∃ g : G, orderOf g = 5) ∧ (∀ g : G, g ^ 12 = 1) ∧ (∀ g : G, g ≠ 1 → 1 < orderOf g) ∧
      ∀ g : G, orderOf g ∣ 12) ∧
    (Nat.card (ZMod 2 × ZMod 6) = 12 ∧ (∀ g : ZMod 2 × ZMod 6, 6 • g = 0) ∧
      (∀ g : ZMod 2 × ZMod 6, addOrderOf g ∣ 6) ∧ (¬ ∃ g : ZMod 2 × ZMod 6, addOrderOf g = 12) ∧
      ¬ ∃ g : ZMod 2 × ZMod 6, addOrderOf g = 4) := by
  have six : ∀ g : ZMod 2 × ZMod 6, 6 • g = 0 := by decide
  have d6 : ∀ g : ZMod 2 × ZMod 6, addOrderOf g ∣ 6 := fun g => addOrderOf_dvd_of_nsmul_eq_zero (six g)
  refine ⟨fun G _ hG => ?_, by simp, six, d6, ?_, ?_⟩
  · have d : ∀ g : G, orderOf g ∣ 12 := fun g => hG ▸ orderOf_dvd_natCard g
    refine ⟨?_, fun g => orderOf_dvd_iff_pow_eq_one.1 (d g), fun g hg => ?_, d⟩
    · rintro ⟨g, hg⟩
      exact absurd (hg ▸ d g) (by decide)
    · have h0 : 0 < orderOf g := Nat.pos_of_dvd_of_pos (d g) (by norm_num)
      have h1 : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.1 h)
      omega
  · rintro ⟨g, hg⟩
    exact absurd (hg ▸ d6 g) (by decide)
  · rintro ⟨g, hg⟩
    exact absurd (hg ▸ d6 g) (by decide)

universe u

/-- The numbers of elements that a finite group can have if it contains an element of order `d` and an
element of order `d'`. -/
def Sizes (d d' : ℕ) : Set ℕ :=
  {n | ∃ (G : Type u) (_ : Group G), Finite G ∧ Nat.card G = n ∧ (∃ a : G, orderOf a = d) ∧
    ∃ b : G, orderOf b = d'}

/-- In the residues modulo `n` under addition `n/d` has the order `d`, for each positive divisor `d` of
`n`. -/
theorem order_of_quotient {n d : ℕ} (hn : 0 < n) (h : d ∣ n) : addOrderOf ((n / d : ℕ) : ZMod n) = d := by
  obtain ⟨m, rfl⟩ := h
  have hd : 0 < d := Nat.pos_of_mul_pos_right hn
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  rw [Nat.mul_div_cancel_left m hd, ZMod.addOrderOf_coe _ hn.ne', Nat.gcd_mul_left_left,
    Nat.mul_div_cancel _ hm]

/-- The least size is the least common multiple of the two orders. -/
theorem isLeast_lcm {d d' : ℕ} (h : 0 < d) (h' : 0 < d') : IsLeast (Sizes.{u} d d') (Nat.lcm d d') := by
  have hn : 0 < Nat.lcm d d' := Nat.lcm_pos h h'
  constructor
  · have : NeZero (Nat.lcm d d') := ⟨hn.ne'⟩
    let e : ULift.{u} (Multiplicative (ZMod (Nat.lcm d d'))) ≃* Multiplicative (ZMod (Nat.lcm d d')) :=
      MulEquiv.ulift
    refine ⟨ULift.{u} (Multiplicative (ZMod (Nat.lcm d d'))), inferInstance, inferInstance, ?_,
      ⟨e.symm (Multiplicative.ofAdd ((Nat.lcm d d' / d : ℕ) : ZMod _)), ?_⟩,
      ⟨e.symm (Multiplicative.ofAdd ((Nat.lcm d d' / d' : ℕ) : ZMod _)), ?_⟩⟩
    · rw [Nat.card_congr e.toEquiv]
      exact Nat.card_zmod _
    · rw [MulEquiv.orderOf_eq, orderOf_ofAdd_eq_addOrderOf, order_of_quotient hn (Nat.dvd_lcm_left d d')]
    · rw [MulEquiv.orderOf_eq, orderOf_ofAdd_eq_addOrderOf, order_of_quotient hn (Nat.dvd_lcm_right d d')]
  · rintro n ⟨G, _, _, rfl, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact Nat.le_of_dvd Nat.card_pos (Nat.lcm_dvd (orderOf_dvd_natCard a) (orderOf_dvd_natCard b))

/-- Drill `dev.grp.foundations.order-divides-group-order.circles/smallest-size`. The least number of elements
of a finite group with elements of the orders `4` and `6` is `12`, for `5` and `7` it is `35`, and for `8`
and `12` it is `24`. In general it is the least common multiple of the two orders: the number of elements of
every such group is a multiple of it, and in the residues modulo `n` under addition `n/d` has the order `d`
for each positive divisor `d` of `n`. -/
theorem smallest_size :
    (IsLeast (Sizes.{u} 4 6) 12 ∧ IsLeast (Sizes.{u} 5 7) 35 ∧ IsLeast (Sizes.{u} 8 12) 24) ∧
    (∀ d d' : ℕ, 0 < d → 0 < d' → IsLeast (Sizes.{u} d d') (Nat.lcm d d')) ∧
    (∀ d d' : ℕ, ∀ n ∈ Sizes.{u} d d', d ∣ n ∧ d' ∣ n ∧ Nat.lcm d d' ∣ n) ∧
    (∀ n d : ℕ, 0 < n → d ∣ n → addOrderOf ((n / d : ℕ) : ZMod n) = d) := by
  refine ⟨⟨isLeast_lcm (d := 4) (d' := 6) (by norm_num) (by norm_num),
    isLeast_lcm (d := 5) (d' := 7) (by norm_num) (by norm_num),
    isLeast_lcm (d := 8) (d' := 12) (by norm_num) (by norm_num)⟩,
    fun d d' h h' => isLeast_lcm h h', ?_, fun n d => order_of_quotient⟩
  rintro d d' n ⟨G, _, _, rfl, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
  exact ⟨orderOf_dvd_natCard a, orderOf_dvd_natCard b,
    Nat.lcm_dvd (orderOf_dvd_natCard a) (orderOf_dvd_natCard b)⟩

end Arche.Drills.Items.Circles
