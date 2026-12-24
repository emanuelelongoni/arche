import Mathlib

set_option autoImplicit false

namespace Arche.Drills.Items.PlacementLaws

/-!
Certificates for the drills of `library/drills/placement.yaml` on the laws of a group, powers, orders
and subgroups, from `which-are-groups` to `when-products-are-enough`.

The identity `e` is `1`. `S₃` is `Equiv.Perm (Fin 3)`; the points 1, 2, 3 are `0, 1, 2`, and the right
factor of a product acts first.
-/

/-- `S₃`, with `(1 2)`, `(1 3)` and `(1 2 3)`. -/
abbrev S3 := Equiv.Perm (Fin 3)
abbrev s12 : S3 := Equiv.swap 0 1
abbrev s13 : S3 := Equiv.swap 0 2
abbrev c123 : S3 := c[0, 1, 2]

/-- The set `S` is a group under the operation `op`: `op` does not lead out of `S`, it is associative
on `S`, and `S` has an identity and contains an inverse of each of its elements. -/
def IsGroupOn {α : Type*} (S : Set α) (op : α → α → α) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, op x y ∈ S) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, op (op x y) z = op x (op y z)) ∧
  ∃ e ∈ S, (∀ x ∈ S, op e x = x ∧ op x e = x) ∧ ∀ x ∈ S, ∃ y ∈ S, op x y = e ∧ op y x = e

/-- The set `S` is a subgroup of `G`. -/
def IsSubgroupSet {G : Type*} [Group G] (S : Set G) : Prop := ∃ H : Subgroup G, (H : Set G) = S

/-- Drill `placement/which-are-groups`. The positive rational numbers and `{1, -1}` are groups under
multiplication, and the other four are not groups under the operation named. The rest are the facts of
the explanation: the odd integers and the integers from 0 on are closed, but 3 and 1 have no inverse
there; subtraction is not associative; a constant map of three points has no inverse. The maps of
`{1, 2, 3}` are the functions `Fin 3 → Fin 3`. -/
theorem which_are_groups :
    IsGroupOn {q : ℚ | 0 < q} (· * ·) ∧
    ¬ IsGroupOn {n : ℤ | Odd n} (· * ·) ∧
    ¬ IsGroupOn (Set.univ : Set ℤ) (· - ·) ∧
    IsGroupOn ({1, -1} : Set ℤ) (· * ·) ∧
    ¬ IsGroupOn (Set.univ : Set (Fin 3 → Fin 3)) (· ∘ ·) ∧
    ¬ IsGroupOn {n : ℤ | 0 ≤ n} (· + ·) ∧
    ((∀ x y : ℤ, Odd x → Odd y → Odd (x * y)) ∧ Odd (3 : ℤ) ∧ ¬ ∃ y : ℤ, Odd y ∧ 3 * y = 1) ∧
    ((∀ x y : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ x + y) ∧ ¬ ∃ y : ℤ, 0 ≤ y ∧ 1 + y = 0) ∧
    ((1 : ℤ) - 1 - 1 = -1 ∧ (1 : ℤ) - (1 - 1) = 1) ∧
    (∀ (c : Fin 3) (f : Fin 3 → Fin 3),
      f ∘ (fun _ => c) ≠ id ∧ (fun _ => c) ∘ f ≠ id) := by
  have const : ∀ (c : Fin 3) (f : Fin 3 → Fin 3),
      f ∘ (fun _ => c) ≠ id ∧ (fun _ => c) ∘ f ≠ id := by
    intro c f
    constructor
    · intro h
      have h0 : f c = 0 := congrFun h 0
      have h1 : f c = 1 := congrFun h 1
      exact absurd (h0.symm.trans h1) (by decide)
    · intro h
      have h0 : c = 0 := congrFun h 0
      have h1 : c = 1 := congrFun h 1
      exact absurd (h0.symm.trans h1) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    ⟨fun x y hx hy => hx.mul hy, by decide, ?_⟩, ⟨fun x y hx hy => add_nonneg hx hy, ?_⟩,
    by decide, const⟩
  · refine ⟨fun x hx y hy => ?_, fun x _ y _ z _ => mul_assoc x y z, 1, ?_,
      fun x _ => ⟨one_mul x, mul_one x⟩, fun x hx => ?_⟩
    · exact show 0 < x * y from mul_pos hx hy
    · exact show (0 : ℚ) < 1 from one_pos
    · have h : 0 < x := hx
      exact ⟨x⁻¹, show 0 < x⁻¹ from inv_pos.2 h, mul_inv_cancel₀ h.ne', inv_mul_cancel₀ h.ne'⟩
  · rintro ⟨-, -, e, -, he, hi⟩
    have h1 : e = 1 := by
      have := (he 1 odd_one).1
      simpa using this
    obtain ⟨y, -, hy, -⟩ := hi 3 (by decide : Odd (3 : ℤ))
    simp only at hy
    omega
  · rintro ⟨-, ha, -⟩
    have := ha 1 trivial 1 trivial 1 trivial
    revert this; decide
  · refine ⟨?_, fun x _ y _ z _ => mul_assoc x y z, 1, Or.inl rfl,
      fun x _ => ⟨one_mul x, mul_one x⟩, ?_⟩
    · rintro x (rfl | rfl) y (rfl | rfl) <;> simp
    · rintro x (rfl | rfl)
      · exact ⟨1, Or.inl rfl, by decide, by decide⟩
      · exact ⟨-1, Or.inr rfl, by decide, by decide⟩
  · rintro ⟨-, -, e, -, he, hi⟩
    have h1 : e = id := (he id trivial).1
    obtain ⟨y, -, hy, -⟩ := hi (fun _ => 0) trivial
    exact (const 0 y).2 (hy.trans h1)
  · rintro ⟨-, -, e, -, he, hi⟩
    have h1 := (he 0 (le_refl (0 : ℤ))).1
    obtain ⟨y, hy0, hy, -⟩ := hi 1 (by decide : (0 : ℤ) ≤ 1)
    simp only [Set.mem_ofPred_eq] at h1 hy hy0
    omega
  · rintro ⟨y, -, hy⟩; omega
  · rintro ⟨y, h0, hy⟩; omega

/-- Drill `placement/undo-in-the-right-order`. In every group `c⁻¹ba⁻¹` is the inverse of `ab⁻¹c`, by
the computation of the explanation. In `S₃` with `a = (1 2)`, `b = (1 2 3)`, `c = (1 3)` none of the
other three is. -/
theorem undo_in_the_right_order :
    (∀ (G : Type*) [Group G] (a b c : G),
      (a * b⁻¹ * c)⁻¹ = c⁻¹ * b * a⁻¹ ∧
      (a * b⁻¹ * c) * (c⁻¹ * b * a⁻¹) = a * b⁻¹ * b * a⁻¹ ∧ a * b⁻¹ * b * a⁻¹ = 1) ∧
    ((s12 * c123⁻¹ * s13)⁻¹ ≠ s12⁻¹ * c123 * s13⁻¹ ∧
      (s12 * c123⁻¹ * s13)⁻¹ ≠ s13⁻¹ * c123⁻¹ * s12⁻¹ ∧
      (s12 * c123⁻¹ * s13)⁻¹ ≠ s13 * c123⁻¹ * s12) := by
  exact ⟨fun G _ a b c => ⟨by group, by group, by group⟩, by decide, by decide, by decide⟩

/-- Drill `placement/what-always-holds`. In every group the first, second and fourth statements hold,
the solutions of `ax = b` and of `xa = b` are `a⁻¹b` and `ba⁻¹` and no others, `ax = xb` says
`a = xbx⁻¹`, and `x² = e` says that `x` is its own inverse. In `S₃` there are `a ≠ b` with `ax = xb`,
and an `x` with `ax = b` and `xa ≠ b`. Among the rational numbers other than 0, `-1` has square `1`. -/
theorem what_always_holds :
    (∀ (G : Type*) [Group G] (a b : G),
      (∃! x, a * x = b) ∧ (∀ x, a * x = b * x → a = b) ∧ (∀ x : G, x ^ 2 = x → x = 1) ∧
      (∀ x, a * x = b ↔ x = a⁻¹ * b) ∧ (∀ x, x * a = b ↔ x = b * a⁻¹) ∧
      (∀ x, a * x = x * b ↔ a = x * b * x⁻¹) ∧ (∀ x : G, x ^ 2 = 1 ↔ x⁻¹ = x)) ∧
    (∃ a b x : S3, a * x = x * b ∧ a ≠ b) ∧
    ((-1 : ℚˣ) ^ 2 = 1 ∧ (-1 : ℚˣ) ≠ 1) ∧
    (∃ a b x : S3, a * x = b ∧ x * a ≠ b ∧ a⁻¹ * b ≠ b * a⁻¹) := by
  refine ⟨fun G _ a b => ⟨⟨a⁻¹ * b, by simp, fun y hy => ?_⟩, fun x => mul_right_cancel,
    fun x hx => ?_, fun x => eq_inv_mul_iff_mul_eq.symm, fun x => eq_mul_inv_iff_mul_eq.symm,
    fun x => eq_mul_inv_iff_mul_eq.symm, fun x => ?_⟩,
    ⟨s12, c123⁻¹ * s12 * c123, c123, by decide, by decide⟩,
    ⟨by norm_num, by decide⟩, s12, s12 * s13, s13, rfl, by decide, by decide⟩
  · exact eq_inv_mul_iff_mul_eq.2 hy
  · rw [pow_two] at hx
    exact mul_left_cancel (hx.trans (mul_one x).symm)
  · rw [pow_two, mul_eq_one_iff_inv_eq]

/-- Drill `placement/four-elements`. In every group whose elements are exactly the four different
elements `1, a, b, c`, and in which `a² = b`, the product `bc` is `a` and none of the others; also
`ac = 1` and `ab = c`, and each element stands exactly once in the row of `a`. Such a group exists: the
integers modulo 4 with `a, b, c = 1, 2, 3`. -/
theorem four_elements :
    (∀ (G : Type*) [Group G] (a b c : G), [1, a, b, c].Nodup →
      (∀ x : G, x = 1 ∨ x = a ∨ x = b ∨ x = c) → a ^ 2 = b →
      b * c = a ∧ b * c ≠ 1 ∧ b * c ≠ b ∧ b * c ≠ c ∧
      a * c = 1 ∧ a * b = c ∧ b * c = a * (a * c) ∧ (∀ y, ∃! x, a * x = y)) ∧
    (∃ a b c : Multiplicative (ZMod 4), [1, a, b, c].Nodup ∧
      (∀ x, x = 1 ∨ x = a ∨ x = b ∨ x = c) ∧ a ^ 2 = b) := by
  refine ⟨fun G _ a b c hd hall hab => ?_, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
    Multiplicative.ofAdd 3, by decide, by decide, by decide⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨h1a, h1b, h1c⟩, ⟨hanb, hanc⟩, hbnc, -⟩ := hd
  have hac : a * c = 1 := by
    rcases hall (a * c) with h | h | h | h
    · exact h
    · exact absurd (mul_eq_left.1 h).symm h1c
    · rw [← hab, pow_two] at h
      exact absurd (mul_left_cancel h).symm hanc
    · exact absurd (mul_eq_right.1 h).symm h1a
  have hab' : a * b = c := by
    rcases hall (a * b) with h | h | h | h
    · exact absurd (mul_left_cancel (h.trans hac.symm)) hbnc
    · exact absurd (mul_eq_left.1 h).symm h1b
    · exact absurd (mul_eq_right.1 h).symm h1a
    · exact h
  have hbc' : b * c = a * (a * c) := by rw [← hab, pow_two, mul_assoc]
  have hbc : b * c = a := by rw [hbc', hac, mul_one]
  exact ⟨hbc, hbc ▸ Ne.symm h1a, hbc ▸ hanb, hbc ▸ hanc, hac, hab', hbc',
    fun y => ⟨a⁻¹ * y, by simp, fun x hx => eq_inv_mul_iff_mul_eq.2 hx⟩⟩

/-- Drill `placement/square-of-a-product`. In every group `(ab)² = a²b²` holds exactly when `ab = ba`.
It does not hold for all elements of `S₃`. In `{1, -1}`, here the units of `ℤ`, it holds for `1` and
`-1`, which are different, and among the positive rational numbers for `a = b = 2`, where `a²` and `b²`
are not `1`. -/
theorem square_of_a_product :
    (∀ (G : Type*) [Group G] (a b : G),
      ((a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ a * b = b * a) ∧
      ((a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ a * b * a * b = a * a * b * b)) ∧
    (s12 * s13) ^ 2 ≠ s12 ^ 2 * s13 ^ 2 ∧
    ((∀ x : ℤˣ, x = 1 ∨ x = -1) ∧ ((1 : ℤˣ) * -1) ^ 2 = 1 ^ 2 * (-1) ^ 2 ∧ (1 : ℤˣ) ≠ -1) ∧
    (∃ a b : {q : ℚ // 0 < q}, (a : ℚ) = 2 ∧ (b : ℚ) = 2 ∧ (a * b) ^ 2 = a ^ 2 * b ^ 2 ∧
      a ^ 2 ≠ 1 ∧ b ^ 2 ≠ 1) := by
  have two : (⟨2, by norm_num⟩ : {q : ℚ // 0 < q}) ^ 2 ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  refine ⟨fun G _ a b => ⟨⟨fun h => ?_, fun h => (show Commute a b from h).mul_pow 2⟩, ?_⟩,
    by decide, ⟨Int.units_eq_one_or, by decide, by decide⟩,
    ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, rfl, rfl, mul_pow _ _ _, two, two⟩
  · have h' : a * ((b * a) * b) = a * ((a * b) * b) := by
      simpa only [pow_two, mul_assoc] using h
    exact (mul_right_cancel (mul_left_cancel h')).symm
  · simp only [pow_two, mul_assoc]

/-- Drill `placement/one-power`. In every group the two products are `a⁵` and `a⁻¹`, and `5` and `-1`
are the only exponents for which this is true in every group. All powers of `a` commute. For one given
element of finite order other exponents give the same element too; the question asks for the one that
the laws of exponents yield, which is the one that serves for all groups. -/
theorem one_power :
    (∀ (G : Type*) [Group G] (a : G),
      (a ^ (-2 : ℤ)) ^ 3 * a ^ 10 * (a ^ (-1 : ℤ)) ^ (-1 : ℤ) = a ^ (5 : ℤ) ∧
      (a ^ 3) ^ 2 * (a ^ 7)⁻¹ = a ^ (-1 : ℤ) ∧
      (∀ m n : ℤ, (a ^ m) ^ n = a ^ (m * n) ∧ a ^ m * a ^ n = a ^ (m + n) ∧
        a ^ m * a ^ n = a ^ n * a ^ m)) ∧
    (∀ k : ℤ, (∀ (G : Type) [Group G] (a : G),
      (a ^ (-2 : ℤ)) ^ 3 * a ^ 10 * (a ^ (-1 : ℤ)) ^ (-1 : ℤ) = a ^ k) ↔ k = 5) ∧
    (∀ k : ℤ, (∀ (G : Type) [Group G] (a : G), (a ^ 3) ^ 2 * (a ^ 7)⁻¹ = a ^ k) ↔ k = -1) ∧
    ((-2 : ℤ) * 3 + 10 + (-1) * (-1) = 5 ∧ (3 : ℤ) * 2 - 7 = -1) := by
  have A : ∀ (G : Type) [Group G] (a : G),
      (a ^ (-2 : ℤ)) ^ 3 * a ^ 10 * (a ^ (-1 : ℤ)) ^ (-1 : ℤ) = a ^ (5 : ℤ) := by
    intro G _ a; group
  have B : ∀ (G : Type) [Group G] (a : G), (a ^ 3) ^ 2 * (a ^ 7)⁻¹ = a ^ (-1 : ℤ) := by
    intro G _ a; group
  have inj : ∀ k l : ℤ,
      (Multiplicative.ofAdd (1 : ℤ)) ^ k = (Multiplicative.ofAdd (1 : ℤ)) ^ l → k = l := by
    intro k l h
    have := congrArg Multiplicative.toAdd h
    simpa using this
  refine ⟨fun G _ a => ⟨by group, by group, fun m n => ⟨(zpow_mul a m n).symm,
    (zpow_add a m n).symm, zpow_mul_comm a m n⟩⟩, fun k => ⟨fun h => ?_, ?_⟩,
    fun k => ⟨fun h => ?_, ?_⟩, by decide⟩
  · exact (inj _ _ ((A _ _).symm.trans (h _ _))).symm
  · rintro rfl G _ a; exact A G a
  · exact (inj _ _ ((B _ _).symm.trans (h _ _))).symm
  · rintro rfl G _ a; exact B G a

/-- Drill `placement/orders-of-powers`. In every group an element `g` of order 12 has powers `g²`, `g⁸`,
`g⁹`, `g⁵` of orders 6, 3, 4, 12, and `gᵏ` has order `12 / gcd(12, k)`. The greatest common divisors
are those of the explanation, `(g⁸)³ = g²⁴ = e`, and neither `g⁸` nor `(g⁸)²` is `e`. An element of
order 12 exists. -/
theorem orders_of_powers :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 12 →
      orderOf (g ^ 2) = 6 ∧ orderOf (g ^ 8) = 3 ∧ orderOf (g ^ 9) = 4 ∧ orderOf (g ^ 5) = 12 ∧
      (∀ k : ℕ, orderOf (g ^ k) = 12 / Nat.gcd 12 k) ∧
      (g ^ 8) ^ 3 = g ^ 24 ∧ g ^ 24 = 1 ∧ g ^ 8 ≠ 1 ∧ (g ^ 8) ^ 2 ≠ 1) ∧
    (Nat.gcd 12 2 = 2 ∧ Nat.gcd 12 8 = 4 ∧ Nat.gcd 12 9 = 3 ∧ Nat.gcd 12 5 = 1) ∧
    (∃ g : Multiplicative (ZMod 12), orderOf g = 12) := by
  refine ⟨fun G _ g h => ?_, by decide, Multiplicative.ofAdd 1, ?_⟩
  · have key : ∀ k : ℕ, orderOf (g ^ k) = 12 / Nat.gcd 12 k := by
      intro k
      have hf : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
      rw [hf.orderOf_pow, h]
    refine ⟨key 2, key 8, key 9, key 5, key, (pow_mul g 8 3).symm, ?_, ?_, ?_⟩
    · rw [← orderOf_dvd_iff_pow_eq_one, h]; decide
    · rw [Ne, ← orderOf_dvd_iff_pow_eq_one, h]; decide
    · rw [← pow_mul, Ne, ← orderOf_dvd_iff_pow_eq_one, h]; decide
  · rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- Drill `placement/which-orders-are-left`. In every group `gⁿ = e` holds exactly when the order of `g`
divides `n`, and an element with `g²⁰ = e` and `g¹⁰ ≠ e` has order 4 or 20, so not 2, 5 or 10. The
orders which occur for such elements are exactly 4 and 20. (Lean gives an element of infinite order the
order 0, which divides only 0, so the first statement covers it.) -/
theorem which_orders_are_left :
    (∀ (G : Type*) [Group G] (g : G),
      (∀ n : ℕ, g ^ n = 1 ↔ orderOf g ∣ n) ∧
      (g ^ 20 = 1 → g ^ 10 ≠ 1 → orderOf g ∣ 20 ∧ ¬ orderOf g ∣ 10 ∧
        (orderOf g = 4 ∨ orderOf g = 20) ∧
        orderOf g ≠ 2 ∧ orderOf g ≠ 5 ∧ orderOf g ≠ 10)) ∧
    {n : ℕ | ∃ (G : Type) (_ : Group G) (g : G), g ^ 20 = 1 ∧ g ^ 10 ≠ 1 ∧ orderOf g = n} =
      {4, 20} := by
  have key : ∀ n : ℕ, n ∣ 20 → ¬ n ∣ 10 → n = 4 ∨ n = 20 := by
    intro n h1 h2
    have := Nat.le_of_dvd (by norm_num) h1
    interval_cases n <;> revert h1 h2 <;> decide
  refine ⟨fun G _ g => ⟨fun n => orderOf_dvd_iff_pow_eq_one.symm, fun h1 h2 => ?_⟩, ?_⟩
  · have d1 := orderOf_dvd_iff_pow_eq_one.2 h1
    have d2 : ¬ orderOf g ∣ 10 := fun h => h2 (orderOf_dvd_iff_pow_eq_one.1 h)
    have := key _ d1 d2
    exact ⟨d1, d2, this, by omega, by omega, by omega⟩
  · ext n
    constructor
    · rintro ⟨G, _, g, h1, h2, rfl⟩
      exact key _ (orderOf_dvd_iff_pow_eq_one.2 h1) fun h => h2 (orderOf_dvd_iff_pow_eq_one.1 h)
    · rintro (rfl | rfl)
      · exact ⟨Multiplicative (ZMod 4), inferInstance, Multiplicative.ofAdd 1, by decide, by decide,
          by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]⟩
      · exact ⟨Multiplicative (ZMod 20), inferInstance, Multiplicative.ofAdd 1, by decide,
          by decide, by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]⟩

/-- The number 2 as an element of the group of rational numbers other than 0. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- Drill `placement/subsets-of-the-rationals`. The group is `ℚˣ`. The positive numbers, `{1, -1}` and
the powers of 2 are subgroups, and the integers, the negative numbers and the numbers from 1 on are
not. The integers and the numbers from 1 on are closed under products and contain 2 but not its
inverse, and the product of two negative numbers is never negative. -/
theorem subsets_of_the_rationals :
    ¬ IsSubgroupSet {x : ℚˣ | ∃ n : ℤ, (x : ℚ) = n} ∧
    IsSubgroupSet {x : ℚˣ | 0 < (x : ℚ)} ∧
    ¬ IsSubgroupSet {x : ℚˣ | (x : ℚ) < 0} ∧
    IsSubgroupSet ({1, -1} : Set ℚˣ) ∧
    IsSubgroupSet {x : ℚˣ | ∃ n : ℤ, (x : ℚ) = 2 ^ n} ∧
    ¬ IsSubgroupSet {x : ℚˣ | 1 ≤ (x : ℚ)} ∧
    ((∀ x y : ℚˣ, (∃ n : ℤ, (x : ℚ) = n) → (∃ n : ℤ, (y : ℚ) = n) →
        ∃ n : ℤ, ((x * y : ℚˣ) : ℚ) = n) ∧
      (∃ n : ℤ, (two : ℚ) = n) ∧ ¬ ∃ n : ℤ, ((two⁻¹ : ℚˣ) : ℚ) = n) ∧
    ((∀ x y : ℚˣ, 1 ≤ (x : ℚ) → 1 ≤ (y : ℚ) → 1 ≤ ((x * y : ℚˣ) : ℚ)) ∧
      1 ≤ (two : ℚ) ∧ ¬ 1 ≤ ((two⁻¹ : ℚˣ) : ℚ)) ∧
    (∀ x y : ℚˣ, (x : ℚ) < 0 → (y : ℚ) < 0 → ¬ ((x * y : ℚˣ) : ℚ) < 0) := by
  have t : (two : ℚ) = 2 := rfl
  have ti : ((two⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by rw [Units.val_inv_eq_inv_val, t]; norm_num
  have i1 : ∃ n : ℤ, (two : ℚ) = n := ⟨2, by rw [t]; norm_num⟩
  have i2 : ¬ ∃ n : ℤ, ((two⁻¹ : ℚˣ) : ℚ) = n := by
    rintro ⟨n, hn⟩
    rw [ti] at hn
    have h2 : (1 : ℚ) = ((2 * n : ℤ) : ℚ) := by push_cast; linarith
    have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  have g1 : 1 ≤ (two : ℚ) := by rw [t]; norm_num
  have g2 : ¬ 1 ≤ ((two⁻¹ : ℚˣ) : ℚ) := by rw [ti]; norm_num
  have neg : ∀ x y : ℚˣ, (x : ℚ) < 0 → (y : ℚ) < 0 → ¬ ((x * y : ℚˣ) : ℚ) < 0 := by
    intro x y hx hy
    rw [Units.val_mul]
    exact not_lt.2 (mul_pos_of_neg_of_neg hx hy).le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, i1, i2⟩, ⟨?_, g1, g2⟩, neg⟩
  · rintro ⟨H, hH⟩
    have h : two ∈ (H : Set ℚˣ) := by rw [hH]; exact i1
    have h' : two⁻¹ ∈ (H : Set ℚˣ) := H.inv_mem h
    rw [hH] at h'; exact i2 h'
  · refine ⟨{
      carrier := {x : ℚˣ | 0 < (x : ℚ)}
      one_mem' := ?_
      mul_mem' := ?_
      inv_mem' := ?_ }, rfl⟩
    · intro x y hx hy
      change 0 < ((x * y : ℚˣ) : ℚ)
      rw [Units.val_mul]; exact mul_pos hx hy
    · change 0 < ((1 : ℚˣ) : ℚ)
      rw [Units.val_one]; exact one_pos
    · intro x hx
      change 0 < ((x⁻¹ : ℚˣ) : ℚ)
      rw [Units.val_inv_eq_inv_val]; exact inv_pos.2 hx
  · rintro ⟨H, hH⟩
    have h : (1 : ℚˣ) ∈ (H : Set ℚˣ) := H.one_mem
    rw [hH] at h
    have h' : ((1 : ℚˣ) : ℚ) < 0 := h
    norm_num at h'
  · refine ⟨{ carrier := {1, -1}, one_mem' := Or.inl rfl, mul_mem' := ?_, inv_mem' := ?_ }, rfl⟩
    · rintro x y (rfl | rfl) (rfl | rfl) <;> simp
    · rintro x (rfl | rfl) <;> simp
  · refine ⟨{
      carrier := {x : ℚˣ | ∃ n : ℤ, (x : ℚ) = 2 ^ n}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := ?_
      inv_mem' := ?_ }, rfl⟩
    · rintro x y ⟨m, hm⟩ ⟨n, hn⟩
      exact ⟨m + n, by rw [Units.val_mul, hm, hn, zpow_add₀ two_ne_zero]⟩
    · rintro x ⟨m, hm⟩
      exact ⟨-m, by rw [Units.val_inv_eq_inv_val, hm, zpow_neg]⟩
  · rintro ⟨H, hH⟩
    have h : two ∈ (H : Set ℚˣ) := by rw [hH]; exact g1
    have h' : two⁻¹ ∈ (H : Set ℚˣ) := H.inv_mem h
    rw [hH] at h'; exact g2 h'
  · rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m * n, by rw [Units.val_mul, hm, hn]; push_cast; rfl⟩
  · intro x y hx hy
    rw [Units.val_mul]; exact one_le_mul_of_one_le_of_one_le hx hy

/-- Drill `placement/when-products-are-enough`. Let `S` be non-empty and closed under products, where
the product of an element with itself counts among the products of two elements. In every group `S` is a
subgroup if `G` is finite, if `S` is finite, or if `S` contains the inverses of its elements. If `S` is
finite, each `a ∈ S` has a power `aⁿ = e` with `n ≥ 1`, and `a⁻¹` is `e` or a power `aᵐ` with `m ≥ 1`.
The integers from 0 on, in the abelian group of the integers under addition, are non-empty, closed and
contain the identity, but are not a subgroup, so the other two conditions are not enough, even
together. -/
theorem when_products_are_enough :
    (∀ (G : Type*) [Group G] (S : Set G), S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) →
      (Finite G → IsSubgroupSet S) ∧ (S.Finite → IsSubgroupSet S) ∧
      ((∀ x ∈ S, x⁻¹ ∈ S) → IsSubgroupSet S) ∧
      (Finite G → S.Finite) ∧
      (S.Finite → ∀ a ∈ S, (∃ n : ℕ, 1 ≤ n ∧ a ^ n = 1) ∧
        (a⁻¹ = 1 ∨ ∃ m : ℕ, 1 ≤ m ∧ a⁻¹ = a ^ m)) ∧
      ((∀ x ∈ S, x⁻¹ ∈ S) → (1 : G) ∈ S)) ∧
    (∃ S : Set (Multiplicative ℤ), S = {x | 0 ≤ Multiplicative.toAdd x} ∧ S.Nonempty ∧
      (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ 1 ∈ S ∧ (∀ x y : Multiplicative ℤ, x * y = y * x) ∧
      ¬ IsSubgroupSet S) := by
  constructor
  · intro G _ S hne hmul
    have one (hi : ∀ x ∈ S, x⁻¹ ∈ S) : (1 : G) ∈ S := by
      obtain ⟨a, ha⟩ := hne
      simpa using hmul a ha _ (hi a ha)
    have inv (hi : ∀ x ∈ S, x⁻¹ ∈ S) : IsSubgroupSet S :=
      ⟨{ carrier := S, one_mem' := one hi, mul_mem' := fun {x y} hx hy => hmul x hx y hy,
         inv_mem' := fun {x} hx => hi x hx }, rfl⟩
    have pows : ∀ a ∈ S, ∀ n : ℕ, a ^ (n + 1) ∈ S := by
      intro a ha n
      induction n with
      | zero => simpa using ha
      | succ n ih => rw [pow_succ]; exact hmul _ ih _ ha
    have fin (hS : S.Finite) : ∀ a ∈ S, ∃ n : ℕ, a ^ (n + 1) = 1 := by
      intro a ha
      by_contra hno
      push Not at hno
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => a ^ (n + 1)) ?_ (pows a ha) hS
      have hinf : ¬ IsOfFinOrder a := by
        rw [isOfFinOrder_iff_pow_eq_one]
        rintro ⟨n, hn, h⟩
        exact hno (n - 1) (by rwa [Nat.sub_add_cancel hn])
      intro m n h
      have := injective_pow_iff_not_isOfFinOrder.2 hinf h
      omega
    have expl (hS : S.Finite) : ∀ a ∈ S, (∃ n : ℕ, 1 ≤ n ∧ a ^ n = 1) ∧
        (a⁻¹ = 1 ∨ ∃ m : ℕ, 1 ≤ m ∧ a⁻¹ = a ^ m) := by
      intro a ha
      obtain ⟨n, hn⟩ := fin hS a ha
      refine ⟨⟨n + 1, by omega, hn⟩, ?_⟩
      have h : a⁻¹ = a ^ n := inv_eq_of_mul_eq_one_left (by rwa [← pow_succ])
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · left; simpa using h
      · exact Or.inr ⟨n, hpos, h⟩
    have sfin (hS : S.Finite) : IsSubgroupSet S := by
      refine inv fun a ha => ?_
      rcases (expl hS a ha).2 with h | ⟨m, hm, h⟩
      · have : a = 1 := inv_eq_one.1 h
        rw [h, ← this]; exact ha
      · rw [h, ← Nat.sub_add_cancel hm]; exact pows a ha _
    exact ⟨fun _ => sfin S.toFinite, sfin, inv, fun _ => S.toFinite, expl, one⟩
  · refine ⟨_, rfl, ⟨1, le_refl (0 : ℤ)⟩, fun x hx y hy => ?_, le_refl (0 : ℤ), mul_comm, ?_⟩
    · exact add_nonneg (show 0 ≤ Multiplicative.toAdd x from hx) hy
    · rintro ⟨H, hH⟩
      have h : Multiplicative.ofAdd (1 : ℤ) ∈ (H : Set (Multiplicative ℤ)) := by
        rw [hH]; exact (by decide : (0 : ℤ) ≤ 1)
      have h' : (Multiplicative.ofAdd (1 : ℤ))⁻¹ ∈ (H : Set (Multiplicative ℤ)) := H.inv_mem h
      rw [hH] at h'
      exact absurd (show (0 : ℤ) ≤ -1 from h') (by decide)

end Arche.Drills.Items.PlacementLaws
