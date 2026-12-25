import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.foundations.even-order-has-involution.left-alone`. The
identity `e` is `1` in a group that is written with multiplication, and `0` in the residues `ZMod n` under
addition. `(ZMod n)ˣ` is the group of the residues modulo `n` that have an inverse for multiplication.
`orderOf g` is the order of `g`, and `addOrderOf x` the order under addition. Both are `0` if the order is
infinite. `Nat.card G` is the number of elements of a finite `G`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.LeftAlone

/-! ### Tools -/

/-- An element has order `2` exactly when it is not `e` and its square is `e`. -/
@[to_additive order_two_add /-- An element has order `2` under addition exactly when it is not `0` and its
double is `0`. -/]
theorem order_two {G : Type*} [Group G] (g : G) : orderOf g = 2 ↔ g ≠ 1 ∧ g * g = 1 := by
  rw [orderOf_eq_prime_iff, sq, and_comm]

open Classical in
/-- If `s` exchanges the elements of `S` in pairs and leaves none of them alone, then the elements that lie in
the same pair as `x` are `x` and `s x`. -/
theorem same_pair {X : Type*} (S : Finset X) (s : X → X) (hs : ∀ x, s (s x) = x)
    (hS : ∀ x ∈ S, s x ∈ S) {x : X} (hx : x ∈ S) :
    (S.filter fun y => ({y, s y} : Set X) = {x, s x}) = {x, s x} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    have : y ∈ ({x, s x} : Set X) := h ▸ Set.mem_insert y _
    simpa using this
  · rintro (rfl | rfl)
    · exact ⟨hx, rfl⟩
    · exact ⟨hS x hx, by rw [hs, Set.pair_comm]⟩

/-- The pairs `{g, g⁻¹}` of two different elements. -/
@[to_additive /-- The pairs `{x, -x}` of two different elements. -/]
def invPairs (G : Type*) [Group G] : Set (Set G) := {p | ∃ g : G, g ≠ g⁻¹ ∧ p = {g, g⁻¹}}

/-- In a finite group, two times the number of pairs `{g, g⁻¹}` plus the number of elements that stay alone is
the number of all elements. Those that stay alone are the ones with `gg = e`. -/
@[to_additive count_add /-- In a finite group written with addition, two times the number of pairs `{x, -x}`
plus the number of elements with `x + x = 0` is the number of all elements. -/]
theorem count (G : Type*) [Group G] [Finite G] :
    2 * (invPairs G).ncard + {g : G | g * g = 1}.ncard = Nat.card G := by
  classical
  have := Fintype.ofFinite G
  let S : Finset G := Finset.univ.filter fun g => g ≠ g⁻¹
  have hS : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, inv_inv] at hx ⊢
    exact hx.symm
  have e1 : invPairs G = ↑(S.image fun g => ({g, g⁻¹} : Set G)) := by
    ext p
    simp [invPairs, S, eq_comm]
  have e2 : S.card = (S.image fun g => ({g, g⁻¹} : Set G)).card * 2 := by
    rw [Finset.card_eq_sum_card_image (fun g => ({g, g⁻¹} : Set G)) S]
    refine Finset.sum_const_nat fun p hp => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    rw [same_pair S (fun g => g⁻¹) inv_inv hS hx]
    exact Finset.card_pair (Finset.mem_filter.1 hx).2
  have e3 : {g : G | g * g = 1} = ↑(Finset.univ.filter fun g : G => ¬ g ≠ g⁻¹) := by
    ext g
    simp [mul_eq_one_iff_eq_inv]
  have e4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) fun g => g ≠ g⁻¹
  rw [e1, e3, Set.ncard_coe_finset, Set.ncard_coe_finset, Nat.card_eq_fintype_card, ← Finset.card_univ]
  change S.card + _ = _ at e4
  omega

/-- In a finite group the elements with `gg = e` are one more than the elements of order `2`. -/
theorem one_more (G : Type*) [Group G] [Finite G] :
    {g : G | g * g = 1}.ncard = {g : G | orderOf g = 2}.ncard + 1 := by
  have : {g : G | g * g = 1} = insert 1 {g : G | orderOf g = 2} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, order_two]
    by_cases h : g = 1 <;> simp [h]
  rw [this, Set.ncard_insert_of_notMem (by simp)]

/-- In a finite group with an odd number of elements none has order `2`, and in one with an even number of
elements the number of elements of order `2` is odd. -/
theorem parity (G : Type*) [Group G] [Finite G] :
    (Odd (Nat.card G) → {g : G | orderOf g = 2}.ncard = 0) ∧
    (Even (Nat.card G) → Odd {g : G | orderOf g = 2}.ncard) := by
  have h1 := count G
  have h2 := one_more G
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro g hg
    have : 2 ∣ Nat.card G := (show orderOf g = 2 from hg) ▸ orderOf_dvd_natCard g
    exact Nat.not_even_iff_odd.2 h (even_iff_two_dvd.2 this)
  · rw [Nat.even_iff] at h
    rw [Nat.odd_iff]
    omega

/-! ### How many pairs? -/

/-- Drill `dev.grp.foundations.even-order-has-involution.left-alone/pairs-with-the-inverse`. The numbers of
pairs in the four rows are `4`, `5`, `0` and `4`. The second part says that the groups in the last two rows
consist of the residues of the question. The third says which elements are their own inverses, as in the
explanation, and the last gives the four pairs modulo `11`. -/
theorem pairs_with_the_inverse :
    ((negPairs (ZMod 9)).ncard = 4 ∧ (negPairs (ZMod 12)).ncard = 5 ∧
      (invPairs (ZMod 8)ˣ).ncard = 0 ∧ (invPairs (ZMod 11)ˣ).ncard = 4) ∧
    ((∀ x : ZMod 8, IsUnit x ↔ x ∈ ({1, 3, 5, 7} : Finset (ZMod 8))) ∧
      (∀ x : ZMod 11, IsUnit x ↔ x ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (ZMod 11)))) ∧
    ((∀ x : ZMod 9, x = -x ↔ x = 0) ∧ (∀ x : ZMod 12, x = -x ↔ x = 0 ∨ x = 6) ∧
      (∀ x : (ZMod 8)ˣ, x = x⁻¹) ∧ (∀ x : (ZMod 11)ˣ, x = x⁻¹ ↔ (x : ZMod 11) = 1 ∨ (x : ZMod 11) = 10)) ∧
    ((2 * 6 : ZMod 11) = 1 ∧ (3 * 4 : ZMod 11) = 1 ∧ (5 * 9 : ZMod 11) = 1 ∧ (7 * 8 : ZMod 11) = 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, by decide⟩
  · have h := count_add (ZMod 9)
    have a : {x : ZMod 9 | x + x = 0}.ncard = 1 := by rw [Set.ncard_eq_toFinset_card']; decide
    rw [a, Nat.card_zmod] at h
    omega
  · have h := count_add (ZMod 12)
    have a : {x : ZMod 12 | x + x = 0}.ncard = 2 := by rw [Set.ncard_eq_toFinset_card']; decide
    rw [a, Nat.card_zmod] at h
    omega
  · have h := count (ZMod 8)ˣ
    have a : {x : (ZMod 8)ˣ | x * x = 1}.ncard = 4 := by rw [Set.ncard_eq_toFinset_card']; decide
    have c : Nat.card (ZMod 8)ˣ = 4 := by rw [Nat.card_eq_fintype_card]; decide
    omega
  · have h := count (ZMod 11)ˣ
    have a : {x : (ZMod 11)ˣ | x * x = 1}.ncard = 2 := by rw [Set.ncard_eq_toFinset_card']; decide
    have c : Nat.card (ZMod 11)ˣ = 10 := by rw [Nat.card_eq_fintype_card]; decide
    omega

/-! ### Even or odd? -/

/-- Drill `dev.grp.foundations.even-order-has-involution.left-alone/possible-numbers-of-order-two`. The number
of elements of order `2` is `0` in the residues modulo `3`, `1` in the residues modulo `2`, and `3` in the
pairs of residues modulo `2`, always under addition. In no finite group is it `2` or `4`. The last part is the
explanation, for every finite group: the elements with `gg = e` are one more, there are no elements of order
`2` if the number of elements is odd, and an odd number of them if it is even. -/
theorem possible_numbers_of_order_two :
    ({x : ZMod 3 | addOrderOf x = 2}.ncard = 0 ∧ {x : ZMod 2 | addOrderOf x = 2}.ncard = 1 ∧
      {x : ZMod 2 × ZMod 2 | addOrderOf x = 2}.ncard = 3) ∧
    (∀ (G : Type*) [Group G] [Finite G],
      {g : G | orderOf g = 2}.ncard ≠ 2 ∧ {g : G | orderOf g = 2}.ncard ≠ 4) ∧
    (∀ (G : Type*) [Group G] [Finite G],
      {g : G | g * g = 1}.ncard = {g : G | orderOf g = 2}.ncard + 1 ∧
      (Odd (Nat.card G) → {g : G | orderOf g = 2}.ncard = 0) ∧
      (Even (Nat.card G) → Odd {g : G | orderOf g = 2}.ncard)) := by
  refine ⟨?_, fun G _ _ => ?_, fun G _ _ => ⟨one_more G, parity G⟩⟩
  · simp only [order_two_add, Set.ncard_eq_toFinset_card']
    decide
  · obtain ⟨h1, h2⟩ := parity G
    rcases Nat.even_or_odd (Nat.card G) with h | h
    · have := Nat.odd_iff.1 (h2 h)
      omega
    · have := h1 h
      omega

/-- If `ggg = e` for all `g`, then `gg` is the inverse of `g`, and it differs from `g` for `g ≠ e`. -/
theorem inverse_of_order_three {G : Type*} [Group G] (h : ∀ g : G, g * g * g = 1) (g : G) :
    g⁻¹ = g * g ∧ (g ≠ 1 → g ≠ g * g) :=
  ⟨inv_eq_of_mul_eq_one_left (h g), fun ne e => ne (left_eq_mul.1 e)⟩

/-- If `ggg = e` for all `g` in a finite group, then all elements except `e` stand in pairs `{g, g⁻¹}`. -/
theorem pairs_of_order_three {G : Type*} [Group G] [Finite G] (h : ∀ g : G, g * g * g = 1) :
    Nat.card G = 2 * (invPairs G).ncard + 1 := by
  have a : {g : G | g * g = 1} = {1} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun e => ?_, fun e => by rw [e, one_mul]⟩
    have := h g
    rwa [e, one_mul] at this
  rw [← count G, a, Set.ncard_singleton]

/-- Drill `dev.grp.foundations.even-order-has-involution.left-alone/all-of-order-three`. If every element of a
finite group satisfies `ggg = e`, the number of elements is odd. The rest is the explanation: an even number
would give an element of order `2`, for such an element `ttt = t`, which is not `e`, and if `ggg = e` for all
`g`, then `gg` is the inverse of `g`, it differs from `g` for `g ≠ e`, and all elements except `e` stand in
pairs. -/
theorem all_of_order_three :
    (∀ (G : Type*) [Group G] [Finite G], (∀ g : G, g * g * g = 1) → Odd (Nat.card G)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Even (Nat.card G) → ∃ t : G, orderOf t = 2) ∧
    (∀ (G : Type*) [Group G] (t : G), orderOf t = 2 → t * t * t = t ∧ t ≠ 1) ∧
    (∀ (G : Type*) [Group G], (∀ g : G, g * g * g = 1) → ∀ g : G, g⁻¹ = g * g ∧ (g ≠ 1 → g ≠ g * g)) ∧
    (∀ (G : Type*) [Group G] [Finite G], (∀ g : G, g * g * g = 1) →
      Nat.card G = 2 * (invPairs G).ncard + 1) := by
  refine ⟨fun G _ _ h => ⟨_, pairs_of_order_three h⟩, fun G _ _ h => ?_, fun G _ t h => ?_,
    fun G _ h g => inverse_of_order_three h g, fun G _ _ h => pairs_of_order_three h⟩
  · exact Set.nonempty_of_ncard_ne_zero ((parity G).2 h).pos.ne'
  · obtain ⟨h1, h2⟩ := (order_two t).1 h
    exact ⟨by rw [h2, one_mul], h1⟩

/-! ### The only one -/

/-- Drill `dev.grp.foundations.even-order-has-involution.left-alone/single-element-of-order-two`. In every
group, finite or not, whose only element of order `2` is `t`, every `xtx⁻¹` has order `2`, `t` commutes with
every element, and `tx` has order `6` if `x` has order `3`. The group of the quaternions, in which `m` stands
for `-1`, has `m` as its only element of order `2` and is not abelian, since `ij = k` and `ji = -k`. In the
group with two elements `t` is the only element of order `2`, and it is not a square, because every square is
`e`. The last part shows that the second statement is not empty: modulo `6` under addition `3` is the only
element of order `2`, and `2` has order `3`. -/
theorem single_element_of_order_two :
    (∀ (G : Type*) [Group G] (t : G), orderOf t = 2 → (∀ s : G, orderOf s = 2 → s = t) →
      (∀ x : G, orderOf (x * t * x⁻¹) = 2) ∧ (∀ x : G, t * x = x * t) ∧
      (∀ x : G, orderOf x = 3 → orderOf (t * x) = 6)) ∧
    (∃ m i j k : QuaternionGroup 2,
      (∀ g, g ∈ ({1, m, i, m * i, j, m * j, k, m * k} : Finset (QuaternionGroup 2))) ∧
      Nat.card (QuaternionGroup 2) = 8 ∧ i * i = m ∧ j * j = m ∧ k * k = m ∧
      (∀ g, orderOf g = 2 ↔ g = m) ∧ i * j = k ∧ j * i = m * k ∧ i * j ≠ j * i) ∧
    (∃ t : Multiplicative (ZMod 2), Nat.card (Multiplicative (ZMod 2)) = 2 ∧
      (∀ g, orderOf g = 2 ↔ g = t) ∧
      (∀ x : Multiplicative (ZMod 2), x * x = 1) ∧ ¬ ∃ x : Multiplicative (ZMod 2), t = x * x) ∧
    ((∀ x : ZMod 6, addOrderOf x = 2 ↔ x = 3) ∧ addOrderOf (2 : ZMod 6) = 3) := by
  refine ⟨fun G _ t ht only => ?_, ?_, ?_, ?_, ?_⟩
  · have conj : ∀ x : G, orderOf (x * t * x⁻¹) = 2 := fun x => by
      rw [order_two] at ht ⊢
      refine ⟨fun h => ht.1 (conj_eq_one_iff.1 h), ?_⟩
      rw [conj_mul, ht.2, mul_one, mul_inv_cancel]
    have comm : ∀ x : G, t * x = x * t := fun x => (mul_inv_eq_iff_eq_mul.1 (only _ (conj x))).symm
    refine ⟨conj, comm, fun x hx => ?_⟩
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (comm x) (by rw [ht, hx]; norm_num), ht, hx]
  · refine ⟨.a 2, .a 1, .xa 0, .a 1 * .xa 0, ?_⟩
    simp only [order_two, Nat.card_eq_fintype_card]
    decide
  · refine ⟨Multiplicative.ofAdd 1, ?_⟩
    simp only [order_two, Nat.card_eq_fintype_card]
    decide
  · simp only [order_two_add]
    decide
  · exact addOrderOf_eq_prime (by decide) (by decide)

/-! ### All elements together -/

/-- If `aa = e`, `a ≠ e`, and with each `x` the finite set `S` also contains `ax`, and `xx = e` for all `x` in
`S`, then the product of all elements of `S` is `e` or `a`. -/
theorem second_pairs {G : Type*} [CommGroup G] (S : Finset G) {a : G} (ha : a * a = 1) (ne : a ≠ 1)
    (hS : ∀ x ∈ S, a * x ∈ S) (sq : ∀ x ∈ S, x * x = 1) : ∏ x ∈ S, x = 1 ∨ ∏ x ∈ S, x = a := by
  classical
  let f : G → Set G := fun x => {x, a * x}
  have h : ∏ x ∈ S, x = ∏ _p ∈ S.image f, a := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := S.image f)
      (fun x hx => Finset.mem_image_of_mem f hx)]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    rw [same_pair S (fun x => a * x) (fun x => by rw [← mul_assoc, ha, one_mul]) hS hx,
      Finset.prod_pair (fun e => ne (right_eq_mul.1 e)), mul_left_comm, sq x hx, mul_one]
  rw [h, Finset.prod_const]
  rcases Nat.even_or_odd' (S.image f).card with ⟨n, e | e⟩
  · left
    rw [e, pow_mul, pow_two, ha, one_pow]
  · right
    rw [e, pow_succ, pow_mul, pow_two, ha, one_pow, one_mul]

/-- In a finite abelian group with exactly one element `t` of order `2` the product of all elements is `t`. In
every other finite abelian group it is `e`. -/
theorem product_of_all (G : Type*) [CommGroup G] [Fintype G] :
    (∀ t : G, orderOf t = 2 → (∀ s : G, orderOf s = 2 → s = t) → ∏ x : G, x = t) ∧
    ((¬ ∃! t : G, orderOf t = 2) → ∏ x : G, x = 1) := by
  classical
  let T : Finset G := Finset.univ.filter fun x => x * x = 1
  have mT : ∀ x, x ∈ T ↔ x * x = 1 := fun x => by simp [T]
  have red : ∏ x : G, x = ∏ x ∈ T, x := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : G => x * x = 1)]
    refine (mul_eq_left).2 (Finset.prod_involution (fun x _ => x⁻¹) (fun x _ => mul_inv_cancel x) ?_ ?_
      fun x _ => inv_inv x)
    · intro x hx _ e
      exact (Finset.mem_filter.1 hx).2 (mul_eq_one_iff_eq_inv.2 e.symm)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [← mul_inv_rev, inv_eq_one]
  have move : ∀ a, a * a = 1 → ∀ x ∈ T, a * x ∈ T := fun a ha x hx => by
    rw [mT] at hx ⊢
    rw [mul_mul_mul_comm, ha, hx, one_mul]
  refine ⟨fun t ht only => ?_, fun h => ?_⟩
  · obtain ⟨t1, t2⟩ := (order_two t).1 ht
    have : T = {1, t} := by
      ext x
      rw [mT, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hx => ?_, ?_⟩
      · by_cases h : x = 1
        · exact Or.inl h
        · exact Or.inr (only x ((order_two x).2 ⟨h, hx⟩))
      · rintro (rfl | rfl)
        · exact one_mul 1
        · exact t2
    rw [red, this, Finset.prod_pair t1.symm, one_mul]
  · rw [red]
    by_cases ex : ∃ a : G, orderOf a = 2
    · obtain ⟨a, ha⟩ := ex
      have : ∃ b : G, orderOf b = 2 ∧ b ≠ a := by
        by_contra! c
        exact h ⟨a, ha, c⟩
      obtain ⟨b, hb, ne⟩ := this
      obtain ⟨a1, a2⟩ := (order_two a).1 ha
      obtain ⟨b1, b2⟩ := (order_two b).1 hb
      rcases second_pairs T a2 a1 (move a a2) fun x hx => (mT x).1 hx with e | e
      · exact e
      rcases second_pairs T b2 b1 (move b b2) fun x hx => (mT x).1 hx with e' | e'
      · exact e'
      · exact absurd (e'.symm.trans e) ne
    · have : T = {1} := by
        ext x
        rw [mT, Finset.mem_singleton]
        refine ⟨fun hx => ?_, fun hx => by rw [hx, one_mul]⟩
        by_contra c
        exact ex ⟨x, (order_two x).2 ⟨c, hx⟩⟩
      rw [this, Finset.prod_singleton]

/-- Drill `dev.grp.foundations.even-order-has-involution.left-alone/combine-all-elements`. The results in the
four rows are `5`, `0`, `1` and `9`. The second part says that the groups in the last two rows consist of the
residues of the question. The third gives the elements of order `2`, with the calculations of the explanation.
The last is the reason, for every finite abelian group: with exactly one element of order `2` the product of
all elements is this element, and otherwise it is `e`. -/
theorem combine_all_elements :
    (∑ x : ZMod 10, x = 5 ∧ ∑ x : ZMod 15, x = 0 ∧
      ((∏ x : (ZMod 12)ˣ, x : (ZMod 12)ˣ) : ZMod 12) = 1 ∧
      ((∏ x : (ZMod 10)ˣ, x : (ZMod 10)ˣ) : ZMod 10) = 9) ∧
    ((∀ x : ZMod 12, IsUnit x ↔ x ∈ ({1, 5, 7, 11} : Finset (ZMod 12))) ∧
      (∀ x : ZMod 10, IsUnit x ↔ x ∈ ({1, 3, 7, 9} : Finset (ZMod 10)))) ∧
    ((∀ x : ZMod 10, addOrderOf x = 2 ↔ x = 5) ∧ (∀ x : ZMod 15, addOrderOf x ≠ 2) ∧
      (∀ x : (ZMod 12)ˣ, orderOf x = 2 ↔ (x : ZMod 12) = 5 ∨ (x : ZMod 12) = 7 ∨ (x : ZMod 12) = 11) ∧
      (∀ x : (ZMod 10)ˣ, orderOf x = 2 ↔ (x : ZMod 10) = 9) ∧
      (3 * 3 : ZMod 10) = 9 ∧ (7 * 7 : ZMod 10) = 9 ∧ (3 * 7 : ZMod 10) = 1) ∧
    (∀ (G : Type*) [CommGroup G] [Fintype G],
      (∀ t : G, orderOf t = 2 → (∀ s : G, orderOf s = 2 → s = t) → ∏ x : G, x = t) ∧
      ((¬ ∃! t : G, orderOf t = 2) → ∏ x : G, x = 1)) := by
  refine ⟨by decide, ⟨by decide, by decide⟩, ?_, fun G _ _ => product_of_all G⟩
  simp only [order_two, order_two_add, ne_eq]
  decide

/-! ### Large factorials -/

/-- Drill `dev.grp.foundations.even-order-has-involution.left-alone/remainders-of-factorials`. The remainders
are `22`, `1`, `6` and `0`. The second part is Wilson's theorem for every prime, and the rest are the steps of
the explanation, modulo `23` and modulo `13`, and that `10` divides `9!`. -/
theorem remainders_of_factorials :
    (Nat.factorial 22 % 23 = 22 ∧ Nat.factorial 11 % 13 = 1 ∧ Nat.factorial 10 % 13 = 6 ∧
      Nat.factorial 9 % 10 = 0) ∧
    (∀ p : ℕ, p.Prime → (Nat.factorial (p - 1) : ZMod p) = -1) ∧
    (Nat.Prime 23 ∧ (Nat.factorial 22 : ZMod 23) = -1 ∧ (-1 : ZMod 23) = 22) ∧
    (Nat.Prime 13 ∧ (Nat.factorial 12 : ZMod 13) = -1 ∧
      (Nat.factorial 12 : ZMod 13) = 12 * Nat.factorial 11 ∧
      (12 * Nat.factorial 11 : ZMod 13) = -Nat.factorial 11 ∧ (Nat.factorial 11 : ZMod 13) = 1 ∧
      (Nat.factorial 11 : ZMod 13) = 11 * Nat.factorial 10 ∧
      (11 * Nat.factorial 10 : ZMod 13) = -2 * Nat.factorial 10 ∧ (-2 * 6 : ZMod 13) = 1 ∧
      (∀ x : ZMod 13, -2 * x = 1 ↔ x = 6) ∧ (Nat.factorial 10 : ZMod 13) = 6) ∧
    (¬ Nat.Prime 10 ∧ 2 * 5 = 10 ∧ 10 ∣ Nat.factorial 9) := by
  have w : ∀ p : ℕ, p.Prime → (Nat.factorial (p - 1) : ZMod p) = -1 := fun p hp =>
    haveI := Fact.mk hp
    ZMod.wilsons_lemma p
  have p23 : Nat.Prime 23 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  exact ⟨by decide, w, ⟨p23, w 23 p23, by decide⟩,
    ⟨p13, w 13 p13, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by norm_num, by norm_num, by decide⟩

end Arche.Drills.Items.LeftAlone
