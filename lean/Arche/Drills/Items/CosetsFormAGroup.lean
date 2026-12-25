import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
Certificates for the drills of
`library/drills/dev.grp.cosets.quotient-group.cosets-form-a-group.yaml`.

`g • (N : Set G)` is the coset `gN`, a set, and `(g : G ⧸ N)` is the same coset as an element of the
quotient group. The points `1, 2, 3` of a permutation are `0, 1, 2`, and the products `f * g` of
permutations are read from right to left. In a group written with a plus sign `AddSubgroup` stands
for `Subgroup`, and `addOrderOf` for `orderOf`. The number `0` as an order stands for "infinite".
-/

set_option autoImplicit false

open scoped Pointwise

namespace Arche.Drills.Items.CosetsFormAGroup

/-- `x` lies in the coset `gN` exactly when `x` and `g` name the same element of `G/N`. -/
theorem mem_coset {G : Type*} [Group G] (N : Subgroup G) (g x : G) :
    x ∈ g • (N : Set G) ↔ (x : G ⧸ N) = g := by
  rw [mem_leftCoset_iff, eq_comm, QuotientGroup.eq, SetLike.mem_coe]

/-! ### Set it equal to the identity -/

/-- What follows in any group from `x² = e`, `y³ = e` and `xyxy = e`. -/
theorem relations {Q : Type*} [Group Q] (x y : Q) (ha : x ^ 2 = 1) (hb : y ^ 3 = 1)
    (hab : x * y * x * y = 1) :
    (x * y ^ 2 = y * x ∧ x ^ 3 * y⁻¹ = y * x ∧ y ^ 4 * x⁻¹ = y * x) ∧
      (x⁻¹ = x ∧ y⁻¹ = y ^ 2 ∧ x * y = y ^ 2 * x) := by
  have hx : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by rw [← pow_two, ha])
  have hy : y⁻¹ = y ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, hb])
  have k : x * y = y⁻¹ * x⁻¹ := by
    rw [← mul_inv_rev]; exact eq_inv_of_mul_eq_one_left (by rw [← mul_assoc, hab])
  have k' : y * x = x⁻¹ * y⁻¹ :=
    eq_inv_mul_of_mul_eq (by rw [← mul_assoc]; exact eq_inv_of_mul_eq_one_left hab)
  refine ⟨⟨?_, ?_, ?_⟩, hx, hy, ?_⟩
  · rw [k', hx, hy]
  · rw [k', hx, pow_succ, ha, one_mul]
  · rw [hx, pow_succ, hb, one_mul]
  · rw [k, hx, hy]

/-- Drill `dev.grp.cosets.quotient-group.cosets-form-a-group/three-relations`. Let `N` be normal in
any group, with `a²`, `b³` and `abab` in `N`. Then `ab²`, `a³b⁻¹` and `b⁴a⁻¹` lie in the coset
`baN`. In `G/N` one has `a⁻¹ = a`, `b⁻¹ = b²` and `ab = b²a`, so `ab` and `b²a` lie in one coset.
This can be another one than `baN`: among the permutations of `1, 2, 3` with `N = {e}`,
`a = (1 2)` and `b = (1 2 3)` the conditions hold, and neither `ab` nor `b²a` lies in `baN`. -/
theorem three_relations :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (a b : G),
      a ^ 2 ∈ N → b ^ 3 ∈ N → a * b * a * b ∈ N →
      (a * b ^ 2 ∈ (b * a) • (N : Set G) ∧ a ^ 3 * b⁻¹ ∈ (b * a) • (N : Set G) ∧
        b ^ 4 * a⁻¹ ∈ (b * a) • (N : Set G)) ∧
      ((a : G ⧸ N)⁻¹ = a ∧ (b : G ⧸ N)⁻¹ = (b : G ⧸ N) ^ 2 ∧
        ((a * b : G) : G ⧸ N) = ((b ^ 2 * a : G) : G ⧸ N))) ∧
    (∃ a b : Equiv.Perm (Fin 3), a = c[0, 1] ∧ b = c[0, 1, 2] ∧
      a ^ 2 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) ∧ b ^ 3 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) ∧
      a * b * a * b ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) ∧
      a * b ∉ (b * a) • ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) ∧
      b ^ 2 * a ∉ (b * a) • ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) ∧
      a * b ≠ b * a) := by
  refine ⟨fun G _ N _ a b ha hb hab => ?_, c[0, 1], c[0, 1, 2], rfl, rfl, ?_⟩
  · simp only [mem_coset]
    exact relations (a : G ⧸ N) (b : G ⧸ N) ((QuotientGroup.eq_one_iff _).2 ha)
      ((QuotientGroup.eq_one_iff _).2 hb) ((QuotientGroup.eq_one_iff _).2 hab)
  · simp only [mem_leftCoset_iff, SetLike.mem_coe, Subgroup.mem_bot]
    decide +kernel

/-! ### What does the coset still know? -/

/-- The subgroup `{1, -1}` of the rational numbers other than `0`. -/
def signs : Subgroup ℚˣ where
  carrier := {1, -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro x (rfl | rfl) <;> simp

theorem mem_signs_coset (x y : ℚˣ) : y ∈ x • (signs : Set ℚˣ) ↔ y = x ∨ y = -x := by
  rw [mem_leftCoset_iff]
  change x⁻¹ * y = 1 ∨ x⁻¹ * y = -1 ↔ _
  rw [inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, mul_one, mul_neg_one]

theorem abs_coset (x y : ℚˣ) : y ∈ x • (signs : Set ℚˣ) ↔ |(x : ℚ)| = |(y : ℚ)| := by
  rw [mem_signs_coset, eq_comm (a := |(x : ℚ)|), abs_eq_abs, Units.ext_iff, Units.ext_iff,
    Units.val_neg]

/-- Drill `dev.grp.cosets.quotient-group.cosets-form-a-group/up-to-sign`. For rational numbers `x`
and `y` other than `0`, `y` lies in the coset `xN = {x, -x}` of `N = {1, -1}` exactly when
`|x| = |y|`. Each other condition is neither sufficient nor necessary. Not sufficient: `2` and `3`
have the difference `-1` and the same sign, `2` and `½` have the product `1`, and both pairs lie in
different cosets. Not necessary: `2` and `-2` lie in one coset, with the difference `4`, different
signs and the product `-4`. -/
theorem up_to_sign :
    ((signs : Set ℚˣ) = {1, -1} ∧ ∀ x : ℚˣ, x • (signs : Set ℚˣ) = {x, -x}) ∧
    (∀ x y : ℚˣ, y ∈ x • (signs : Set ℚˣ) ↔ |(x : ℚ)| = |(y : ℚ)|) ∧
    (∃ x y : ℚˣ, (x : ℚ) = 2 ∧ (y : ℚ) = 3 ∧ (x : ℚ) - y = -1 ∧ 0 < (x : ℚ) ∧ 0 < (y : ℚ) ∧
      y ∉ x • (signs : Set ℚˣ)) ∧
    (∃ x y : ℚˣ, (x : ℚ) = 2 ∧ (y : ℚ) = 1 / 2 ∧ (x : ℚ) * y = 1 ∧ y ∉ x • (signs : Set ℚˣ)) ∧
    (∃ x y : ℚˣ, (x : ℚ) = 2 ∧ (y : ℚ) = -2 ∧ y ∈ x • (signs : Set ℚˣ) ∧
      ¬ ((x : ℚ) - y = 1 ∨ (x : ℚ) - y = -1) ∧ ¬ (0 < (x : ℚ) ↔ 0 < (y : ℚ)) ∧
      ¬ ((x : ℚ) * y = 1 ∨ (x : ℚ) * y = -1)) := by
  refine ⟨⟨rfl, fun x => Set.ext fun y => mem_signs_coset x y⟩, abs_coset,
    ⟨.mk0 2 (by norm_num), .mk0 3 (by norm_num), rfl, rfl, ?_⟩,
    ⟨.mk0 2 (by norm_num), .mk0 (1 / 2) (by norm_num), rfl, rfl, ?_⟩,
    ⟨.mk0 2 (by norm_num), .mk0 (-2) (by norm_num), rfl, rfl, ?_⟩⟩ <;>
  · rw [abs_coset]
    norm_num [abs_of_pos]

/-! ### The order of a coset -/

/-- The coset of `1` in `ℤ/nℤ` has order `n`. -/
theorem order_of_one (n : ℕ) : addOrderOf ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = n := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.2 ?_) ?_
  · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, Int.mem_zmultiples_iff]
    simp
  · have h := addOrderOf_nsmul_eq_zero ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ))
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, Int.mem_zmultiples_iff] at h
    rw [nsmul_one] at h
    exact Int.natCast_dvd_natCast.1 h

/-- Drill `dev.grp.cosets.quotient-group.cosets-form-a-group/a-coset-of-order-six`. Let `N` be
normal in any group, finite or not, and let `gN` have order `6`. Then `g⁶ ∈ N`, `g³ ∉ N`,
`g⁷ ∈ gN`, and the order of `g` is infinite or a multiple of `6`. In general `g^k` lies in `N`
exactly when `6` divides `k`. The other two options fail for `1` in `ℤ` and `N = 6ℤ`: the coset has
order `6`, a multiple `k · 1` is `0` only for `k = 0`, and every member of the coset has infinite
order. -/
theorem a_coset_of_order_six :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (g : G), orderOf (g : G ⧸ N) = 6 →
      (g ^ 6 ∈ N ∧ g ^ 3 ∉ N ∧ g ^ 7 ∈ g • (N : Set G) ∧
        (¬ IsOfFinOrder g ∨ 6 ∣ orderOf g)) ∧
      ∀ k : ℤ, g ^ k ∈ N ↔ 6 ∣ k) ∧
    (addOrderOf ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ)) = 6 ∧
      6 • (1 : ℤ) ≠ 0 ∧ (∀ k : ℤ, k • (1 : ℤ) = 0 ↔ k = 0) ∧
      ∀ x ∈ (1 : ℤ) +ᵥ (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ),
        ¬ IsOfFinAddOrder x ∧ addOrderOf x ≠ 6) := by
  refine ⟨fun G _ N _ g h => ?_, order_of_one 6, by norm_num, fun k => by simp, fun x hx => ?_⟩
  · have key : ∀ k : ℤ, g ^ k ∈ N ↔ 6 ∣ k := fun k => by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, ← orderOf_dvd_iff_zpow_eq_one, h]
      rfl
    have key' : ∀ k : ℕ, g ^ k ∈ N ↔ 6 ∣ k := fun k => by
      rw [← zpow_natCast, key]; norm_cast
    refine ⟨⟨(key' 6).2 (by decide), fun e => absurd ((key' 3).1 e) (by decide), ?_, Or.inr ?_⟩,
      key⟩
    · rw [mem_leftCoset_iff, pow_succ', inv_mul_cancel_left]
      exact (key' 6).2 (by decide)
    · exact (key' _).1 (by rw [pow_orderOf_eq_one]; exact N.one_mem)
  · have x0 : x ≠ 0 := by
      rintro rfl
      rw [mem_leftAddCoset_iff, SetLike.mem_coe, Int.mem_zmultiples_iff] at hx
      omega
    have i : ¬ IsOfFinAddOrder x := by rwa [isOfFinAddOrder_iff_eq_zero]
    exact ⟨i, by rw [addOrderOf_eq_zero i]; decide⟩

/-! ### What comes down? -/

/-- Drill `dev.grp.cosets.quotient-group.cosets-form-a-group/which-properties-pass`. For every group
`G` and every normal `N`: if `x² = e` for all `x`, this holds in `G/N`; if every element of `G` is a
square, so is every element of `G/N`; if `a` and `b` generate `G`, then `aN` and `bN` generate
`G/N`. The other two properties do not pass. In `ℤ` only `0` has finite order, and in `ℤ/2ℤ` the
coset of `1`, which is not the identity, has order `2`. For `N = G` the quotient of any group has
only one element, so none other than `e`; and `ℤ` has an element other than `0` that commutes with
all. -/
theorem which_properties_pass :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      ((∀ x : G, x ^ 2 = 1) → ∀ q : G ⧸ N, q ^ 2 = 1) ∧
      ((∀ x : G, ∃ y : G, x = y ^ 2) → ∀ q : G ⧸ N, ∃ r : G ⧸ N, q = r ^ 2) ∧
      (∀ a b : G, Subgroup.closure {a, b} = ⊤ →
        Subgroup.closure {(a : G ⧸ N), (b : G ⧸ N)} = ⊤)) ∧
    ((∀ x : ℤ, IsOfFinAddOrder x ↔ x = 0) ∧
      ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) ≠ 0 ∧
      addOrderOf ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) = 2) ∧
    ((∃ z : ℤ, z ≠ 0 ∧ ∀ x : ℤ, z + x = x + z) ∧
      (¬ ∃ z : ℤ ⧸ (⊤ : AddSubgroup ℤ), z ≠ 0 ∧ ∀ x, z + x = x + z) ∧
      ∀ (G : Type*) [Group G], ¬ ∃ z : G ⧸ (⊤ : Subgroup G), z ≠ 1 ∧ ∀ x, z * x = x * z) := by
  have two := order_of_one 2
  refine ⟨fun G _ N _ => ⟨fun h q => ?_, fun h q => ?_, fun a b h => ?_⟩,
    ⟨isOfFinAddOrder_iff_eq_zero, fun e => ?_, two⟩,
    ⟨1, one_ne_zero, fun x => add_comm _ _⟩, ?_, fun G _ => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, h, QuotientGroup.mk_one]
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := h x
    exact ⟨y, rfl⟩
  · have m := congrArg (Subgroup.map (QuotientGroup.mk' N)) h
    rw [MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at m
    exact m
  · push_cast at two
    rw [e, addOrderOf_zero] at two
    omega
  · rintro ⟨z, hz, -⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact hz ((QuotientAddGroup.eq_zero_iff x).2 trivial)
  · rintro ⟨z, hz, -⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    exact hz ((QuotientGroup.eq_one_iff x).2 trivial)

/-- In an abelian group the factors can be sorted, and only the exponents count. -/
theorem sorted {Q : Type*} [CommGroup Q] (x y : Q) :
    x⁻¹ * y⁻¹ * x * y = 1 ∧ (x * y) ^ 2 * y ^ (-2 : ℤ) * x ^ (-2 : ℤ) = 1 ∧
      x * y ^ 2 * x⁻¹ * y ^ (-2 : ℤ) = 1 := by
  simp only [zpow_neg, zpow_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_right_comm x⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel]
  · rw [mul_pow, mul_inv_cancel_right, mul_inv_cancel]
  · rw [mul_right_comm x, mul_inv_cancel, one_mul, mul_inv_cancel]

/-- Drill `dev.grp.cosets.quotient-group.cosets-form-a-group/when-the-quotient-is-abelian`. If `N`
is normal in any group `G` and `G/N` is abelian, then `a⁻¹b⁻¹ab`, `(ab)²b⁻²a⁻²` and `ab²a⁻¹b⁻²` lie
in `N` for all `a` and `b`. For `G = ℤ`, `N = {0}` and `a = b = 1` the quotient is abelian, and `ab`
and `abab⁻¹` are both `2`, which does not lie in `N`. -/
theorem when_the_quotient_is_abelian :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], (∀ p q : G ⧸ N, p * q = q * p) →
      ∀ a b : G, a⁻¹ * b⁻¹ * a * b ∈ N ∧ (a * b) ^ 2 * b ^ (-2 : ℤ) * a ^ (-2 : ℤ) ∈ N ∧
        a * b ^ 2 * a⁻¹ * b ^ (-2 : ℤ) ∈ N) ∧
    ((∀ p q : ℤ ⧸ (⊥ : AddSubgroup ℤ), p + q = q + p) ∧
      ∃ a b : ℤ, a = 1 ∧ b = 1 ∧ a + b = 2 ∧ a + b + a + -b = 2 ∧
        a + b ∉ (⊥ : AddSubgroup ℤ) ∧ a + b + a + -b ∉ (⊥ : AddSubgroup ℤ)) := by
  refine ⟨fun G _ N _ h a b => ?_, fun p q => add_comm p q, 1, 1, rfl, rfl, by norm_num,
    by norm_num, by simp [AddSubgroup.mem_bot], by simp [AddSubgroup.mem_bot]⟩
  simp only [← QuotientGroup.eq_one_iff]
  exact @sorted (G ⧸ N) { (inferInstance : Group (G ⧸ N)) with mul_comm := h } a b

/-! ### From the pieces to the group -/

/-- Drill `dev.grp.cosets.quotient-group.cosets-form-a-group/three-and-two`. Let `N` be normal in
any group `G`, with `3` elements, and let `G/N` have `2` elements. Then `G` has `6` elements, `G`
has an element of order `2`, and `N` is its only subgroup with `3` elements. In detail: for `g`
outside `N`, `g²` lies in `N`, `g³` lies in `gN`, and `g³` has order `2`; and `x³ = e` only for `x`
in `N`. The other two options are not sure. The even permutations among those of `1, 2, 3` have such
pieces, and there the group is not abelian and has no element of order `6`. The residues modulo `6`
with `N = {0, 2, 4}` have such pieces too, are abelian, and have an element of order `6`. -/
theorem three_and_two :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      Nat.card N = 3 → Nat.card (G ⧸ N) = 2 →
      (Nat.card G = 6 ∧ (∃ x : G, orderOf x = 2) ∧ ∀ K : Subgroup G, Nat.card K = 3 → K = N) ∧
      (∀ g ∉ N, g ^ 2 ∈ N ∧ g ^ 3 ∈ g • (N : Set G) ∧ orderOf (g ^ 3) = 2) ∧
      ∀ x : G, x ^ 3 = 1 → x ∈ N) ∧
    ((alternatingGroup (Fin 3)).Normal ∧ Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 ∧
      (¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x) ∧
      ¬ ∃ x : Equiv.Perm (Fin 3), orderOf x = 6) ∧
    ((AddSubgroup.zmultiples (2 : ZMod 6)).Normal ∧
      (AddSubgroup.zmultiples (2 : ZMod 6) : Set (ZMod 6)) = {0, 2, 4} ∧
      Nat.card (AddSubgroup.zmultiples (2 : ZMod 6)) = 3 ∧
      Nat.card (ZMod 6 ⧸ AddSubgroup.zmultiples (2 : ZMod 6)) = 2 ∧
      (∀ x y : ZMod 6, x + y = y + x) ∧ ∃ x : ZMod 6, addOrderOf x = 6) := by
  refine ⟨fun G _ N _ h3 h2 => ?_, ⟨inferInstance, ?_, ?_, by decide +kernel, ?_⟩,
    inferInstance, ?_, ?_, ?_, add_comm, 1, ZMod.addOrderOf_one 6⟩
  · have i2 : N.index = 2 := h2
    have c : Nat.card G = 6 := by rw [← N.card_mul_index, h3, i2]
    have cube : ∀ x ∈ N, x ^ 3 = 1 := fun x hx => by
      have := pow_card_eq_one' (x := (⟨x, hx⟩ : N))
      rw [h3] at this
      exact congrArg Subtype.val this
    have sq : ∀ x : G, x ^ 2 ∈ N := fun x => Subgroup.sq_mem_of_index_two i2 x
    have back : ∀ x : G, x ^ 3 = 1 → x ∈ N := fun x hx => by
      have : x = x ^ 3 * (x ^ 2)⁻¹ := by group
      rw [this, hx, one_mul]
      exact N.inv_mem (sq x)
    have out : ∀ g ∉ N, g ^ 2 ∈ N ∧ g ^ 3 ∈ g • (N : Set G) ∧ orderOf (g ^ 3) = 2 := fun g hg => by
      refine ⟨sq g, ?_, orderOf_eq_prime ?_ fun e => hg (back g e)⟩
      · rw [mem_leftCoset_iff, pow_succ', inv_mul_cancel_left]; exact sq g
      · rw [← pow_mul, mul_comm, pow_mul, cube _ (sq g)]
    refine ⟨⟨c, ?_, fun K hK => ?_⟩, out, back⟩
    · obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by
        by_contra! t
        rw [(Subgroup.eq_top_iff' N).2 t, Subgroup.index_top] at i2
        omega
      exact ⟨_, (out g hg).2.2⟩
    · have : Finite N := Nat.finite_of_card_ne_zero (by omega)
      refine Subgroup.eq_of_le_of_card_ge (fun x hx => back x ?_) (by omega)
      have := pow_card_eq_one' (x := (⟨x, hx⟩ : K))
      rw [hK] at this
      exact congrArg Subtype.val this
  · have c := (alternatingGroup (Fin 3)).card_mul_index
    rw [alternatingGroup.index_eq_two, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)),
      Fintype.card_perm, Fintype.card_fin] at c
    change _ = 6 at c
    omega
  · exact alternatingGroup.index_eq_two
  · rintro ⟨x, hx⟩
    have small : ∀ x : Equiv.Perm (Fin 3), x ^ 2 = 1 ∨ x ^ 3 = 1 := by decide +kernel
    rcases small x with e | e <;> have d := orderOf_dvd_of_pow_eq_one e <;> rw [hx] at d <;>
      revert d <;> decide
  · ext x
    rw [SetLike.mem_coe, ← mem_multiples_iff_mem_zmultiples, mem_multiples_iff_mem_range_addOrderOf,
      addOrderOf_eq_prime (p := 3) (by decide) (by decide)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  · rw [Nat.card_zmultiples, addOrderOf_eq_prime (p := 3) (by decide) (by decide)]
  · have c := (AddSubgroup.zmultiples (2 : ZMod 6)).card_mul_index
    rw [Nat.card_zmultiples, addOrderOf_eq_prime (p := 3) (by decide) (by decide),
      Nat.card_zmod] at c
    change (AddSubgroup.zmultiples (2 : ZMod 6)).index = 2
    omega

end Arche.Drills.Items.CosetsFormAGroup
