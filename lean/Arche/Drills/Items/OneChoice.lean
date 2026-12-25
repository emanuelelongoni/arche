import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-!
Certificates for the drills of
`library/drills/dev.grp.homs.maps-from-cyclic.one-choice.yaml`.

`S₃` is `Equiv.Perm (Fin 3)`, with the points 1, 2, 3 written `0, 1, 2` and products read from right to
left. The symmetries of a square are `DihedralGroup 4`: `r i` are the rotations, `sr i` the reflections.
Groups written with addition are used as `ZMod n` and `ℤ`, or as `Multiplicative` of these where a
homomorphism goes to or from a group written with multiplication.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.OneChoice

open Equiv

/-! ### How much must one know? -/

instance (s : Perm (Fin 3)) : Decidable (∃ i j, i ≠ j ∧ s = swap i j) :=
  inferInstanceAs (Decidable (∃ i : Fin 3, ∃ j : Fin 3, i ≠ j ∧ s = swap i j))

/-- Two different swaps, or a swap and a 3-cycle, give all six elements of `S₃` as products. -/
theorem products : ∀ s : Perm (Fin 3), (∃ i j, i ≠ j ∧ s = swap i j) →
    (∀ t : Perm (Fin 3), (∃ i j, i ≠ j ∧ t = swap i j) → s ≠ t →
      ∀ z, z = 1 ∨ z = s ∨ z = t ∨ z = s * t ∨ z = t * s ∨ z = s * t * s) ∧
    (∀ t : Perm (Fin 3), t = c[0, 1, 2] ∨ t = c[0, 2, 1] →
      ∀ z, z = 1 ∨ z = s ∨ z = t ∨ z = s * t ∨ z = t * s ∨ z = s * t * s) := by
  intro s hs
  constructor
  · revert s
    decide +kernel
  · revert s
    decide +kernel

/-- A subgroup that contains `s` and `t` contains these products. -/
theorem full {K : Subgroup (Perm (Fin 3))} {s t : Perm (Fin 3)} (hs : s ∈ K) (ht : t ∈ K)
    (h : ∀ z, z = 1 ∨ z = s ∨ z = t ∨ z = s * t ∨ z = t * s ∨ z = s * t * s) : K = ⊤ := by
  refine (Subgroup.eq_top_iff' K).2 fun z => ?_
  rcases h z with rfl | rfl | rfl | rfl | rfl | rfl
  · exact K.one_mem
  · exact hs
  · exact ht
  · exact K.mul_mem hs ht
  · exact K.mul_mem ht hs
  · exact K.mul_mem (K.mul_mem hs ht) hs

/-- `dev.grp.homs.maps-from-cyclic.one-choice/enough-to-know`. For any two homomorphisms from `S₃` to any
group: if they agree on `(1 2)` and `(1 3)`, or on `(1 2)` and `(1 2 3)`, or on `(2 3)` and `(1 3 2)`, they
are equal. Agreement on `(1 2 3)`, or on both 3-cycles, is not enough: the sign and the homomorphism that
sends everything to `1` agree there and differ at every swap. Also the reasons: the elements where two
homomorphisms agree form a subgroup, a subgroup with two different swaps or with a swap and a 3-cycle is all
of `S₃`, and the two 3-cycles generate a subgroup of order three. -/
theorem enough_to_know :
    (∀ (H : Type*) [Group H] (f g : Perm (Fin 3) →* H),
      (f c[0, 1] = g c[0, 1] → f c[0, 2] = g c[0, 2] → f = g) ∧
      (f c[0, 1] = g c[0, 1] → f c[0, 1, 2] = g c[0, 1, 2] → f = g) ∧
      (f c[1, 2] = g c[1, 2] → f c[0, 2, 1] = g c[0, 2, 1] → f = g) ∧
      ∃ E : Subgroup (Perm (Fin 3)), ∀ x, x ∈ E ↔ f x = g x) ∧
    (∃ f g : Perm (Fin 3) →* ℤˣ, f = Perm.sign ∧ (∀ x, g x = 1) ∧
      f c[0, 1, 2] = g c[0, 1, 2] ∧ f c[0, 2, 1] = g c[0, 2, 1] ∧
      (∀ i j, i ≠ j → f (swap i j) ≠ g (swap i j)) ∧ f ≠ g) ∧
    (∀ (K : Subgroup (Perm (Fin 3))) (i j : Fin 3), i ≠ j → swap i j ∈ K →
      (∀ k l, k ≠ l → swap i j ≠ swap k l → swap k l ∈ K → K = ⊤) ∧
      (c[0, 1, 2] ∈ K ∨ c[0, 2, 1] ∈ K → K = ⊤)) ∧
    Nat.card (Subgroup.closure {(c[0, 1, 2] : Perm (Fin 3)), c[0, 2, 1]}) = 3 := by
  have gen : ∀ (K : Subgroup (Perm (Fin 3))) (i j : Fin 3), i ≠ j → swap i j ∈ K →
      (∀ k l, k ≠ l → swap i j ≠ swap k l → swap k l ∈ K → K = ⊤) ∧
      (c[0, 1, 2] ∈ K ∨ c[0, 2, 1] ∈ K → K = ⊤) := by
    intro K i j hij hs
    obtain ⟨p, q⟩ := products (swap i j) ⟨i, j, hij, rfl⟩
    refine ⟨fun k l hkl ne ht => full hs ht (p _ ⟨k, l, hkl, rfl⟩ ne), ?_⟩
    rintro (ht | ht)
    · exact full hs ht (q _ (Or.inl rfl))
    · exact full hs ht (q _ (Or.inr rfl))
  have e01 : (c[0, 1] : Perm (Fin 3)) = swap 0 1 := by decide
  have e02 : (c[0, 2] : Perm (Fin 3)) = swap 0 2 := by decide
  have e12 : (c[1, 2] : Perm (Fin 3)) = swap 1 2 := by decide
  refine ⟨fun H _ f g => ?_, ⟨Perm.sign, 1, rfl, fun _ => rfl, by decide, by decide, ?_, ?_⟩, gen, ?_⟩
  · have done : f.eqLocus g = ⊤ → f = g := fun h =>
      MonoidHom.ext fun x => (h ▸ Subgroup.mem_top x : x ∈ f.eqLocus g)
    rw [e01, e02, e12]
    exact ⟨fun h k => done ((gen _ 0 1 (by decide) h).1 0 2 (by decide) (by decide) k),
      fun h k => done ((gen _ 0 1 (by decide) h).2 (Or.inl k)),
      fun h k => done ((gen _ 1 2 (by decide) h).2 (Or.inr k)), f.eqLocus g, fun _ => Iff.rfl⟩
  · intro i j hij
    rw [Perm.sign_swap hij]
    exact (by decide : (-1 : ℤˣ) ≠ 1)
  · intro h
    exact absurd (DFunLike.congr_fun h (swap 0 1)) (by decide)
  · have z : Subgroup.closure {(c[0, 1, 2] : Perm (Fin 3)), c[0, 2, 1]} =
        Subgroup.zpowers c[0, 1, 2] := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact Subgroup.mem_zpowers _
        · exact ⟨2, by decide⟩
      · rw [Subgroup.zpowers_le]
        exact Subgroup.subset_closure (Or.inl rfl)
    rw [z, Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)

/-! ### Which values are allowed? -/

/-- In a group generated by `a`, of order `n`, there is a homomorphism with `f a = h` exactly when
`h ^ n = 1`. -/
theorem exists_iff {A H : Type*} [Group A] [Group H] {a : A} (ha : ∀ x, x ∈ Subgroup.zpowers a)
    (h : H) : (∃ f : A →* H, f a = h) ↔ h ^ orderOf a = 1 := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  · intro e
    exact ⟨monoidHomOfForallMemZpowers ha (orderOf_dvd_of_pow_eq_one e),
      monoidHomOfForallMemZpowers_apply_gen ha _⟩

/-- A homomorphism from a group generated by `a` is known by its value at `a`. -/
theorem value_decides {A H : Type*} [Group A] [Group H] {a : A} (ha : ∀ x, x ∈ Subgroup.zpowers a)
    {f g : A →* H} (h : f a = g a) : f = g :=
  (MonoidHom.eq_iff_eq_on_generator ha f g).2 h

/-- It is injective exactly when the value has the same order as `a`. -/
theorem injective_iff {A H : Type*} [Group A] [Group H] {a : A} (ha : ∀ x, x ∈ Subgroup.zpowers a)
    (f : A →* H) : Function.Injective f ↔ orderOf (f a) = orderOf a := by
  refine ⟨fun i => orderOf_injective f i a, fun o => (injective_iff_map_eq_one f).2 fun x hx => ?_⟩
  obtain ⟨k, rfl⟩ := ha x
  change f (a ^ k) = 1 at hx
  change a ^ k = 1
  rw [map_zpow, ← orderOf_dvd_iff_zpow_eq_one, o] at hx
  exact orderOf_dvd_iff_zpow_eq_one.1 hx

/-- `1` generates the residues modulo `n`. -/
theorem one_generates (n : ℕ) (x : Multiplicative (ZMod n)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod n)) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
  exact ⟨k, by
    change Multiplicative.ofAdd (k • (1 : ZMod n)) = x
    rw [zsmul_one, hk]; rfl⟩

/-- The order of `1` modulo `n`. -/
theorem order_one (n : ℕ) : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- `dev.grp.homs.maps-from-cyclic.one-choice/orders-of-the-value`. Let `A` be generated by `a` of order 6,
and `h` any element of any group. A homomorphism with `f a = h` exists exactly when `h ^ 6 = 1`, that is, when
the order of `h` divides 6. So it exists if `h` has order 1, 3 or 6, and not if `h` has order 4, 12 or infinite
order (`orderOf h = 0`). It is not injective if the order of `h` is not 6. Such `A` and elements of each order
exist. -/
theorem orders_of_the_value :
    (∀ (A H : Type*) [Group A] [Group H] (a : A) (h : H), (∀ x, x ∈ Subgroup.zpowers a) →
      orderOf a = 6 →
      ((∃ f : A →* H, f a = h) ↔ h ^ 6 = 1) ∧ (h ^ 6 = 1 ↔ orderOf h ∣ 6) ∧
      (orderOf h = 1 → ∃ f : A →* H, f a = h) ∧
      (orderOf h = 4 → (¬ ∃ f : A →* H, f a = h) ∧ h ^ 6 = h ^ 2 ∧ h ^ 2 ≠ 1) ∧
      (orderOf h = 3 → ∃ f : A →* H, f a = h) ∧
      (orderOf h = 12 → (¬ ∃ f : A →* H, f a = h) ∧ h ^ 6 ≠ 1) ∧
      (orderOf h = 6 → ∃ f : A →* H, f a = h) ∧
      (¬ IsOfFinOrder h → (¬ ∃ f : A →* H, f a = h) ∧ ∀ n, 0 < n → h ^ n ≠ 1) ∧
      (∀ f : A →* H, f a = h → orderOf h < 6 → ¬ Function.Injective f)) ∧
    (∀ n, ∃ a : Multiplicative (ZMod n), (∀ x, x ∈ Subgroup.zpowers a) ∧ orderOf a = n) := by
  refine ⟨fun A H _ _ a h ha o => ?_, fun n => ⟨.ofAdd 1, one_generates n, order_one n⟩⟩
  · have e := exists_iff ha h
    rw [o] at e
    have d : h ^ 6 = 1 ↔ orderOf h ∣ 6 := orderOf_dvd_iff_pow_eq_one.symm
    refine ⟨e, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; rw [e, d, k]; decide
    · intro k
      refine ⟨by rw [e, d, k]; decide, ?_, ?_⟩
      · rw [pow_eq_pow_iff_modEq, k]; decide
      · rw [ne_eq, ← orderOf_dvd_iff_pow_eq_one, k]; decide
    · intro k; rw [e, d, k]; decide
    · intro k
      exact ⟨by rw [e, d, k]; decide, by rw [ne_eq, d, k]; decide⟩
    · intro k; rw [e, d, k]
    · intro k
      have k' : ∀ n, 0 < n → h ^ n ≠ 1 := fun n hn hh => k (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hh⟩)
      exact ⟨by rw [e]; exact k' 6 (by decide), k'⟩
    · rintro f rfl lt i
      rw [(injective_iff ha f).1 i, o] at lt
      exact lt.false

/-! ### Count them in the target -/

/-- The homomorphisms from the residues modulo `n` belong to the solutions of `x ^ n = 1`, by the value at
`1`. -/
noncomputable def solutions (n : ℕ) (H : Type*) [Group H] :
    (Multiplicative (ZMod n) →* H) ≃ {x : H // x ^ n = 1} :=
  Equiv.ofBijective
    (fun f => ⟨f (.ofAdd 1), by simpa only [order_one] using (exists_iff (one_generates n) _).1 ⟨f, rfl⟩⟩)
    ⟨fun _ _ h => value_decides (one_generates n) (Subtype.ext_iff.1 h), fun x => by
      obtain ⟨f, hf⟩ := (exists_iff (one_generates n) x.1).2 (by rw [order_one]; exact x.2)
      exact ⟨f, Subtype.ext hf⟩⟩

/-- The injective ones belong to the elements of order exactly `n`. -/
noncomputable def injectives (n : ℕ) (H : Type*) [Group H] :
    {f : Multiplicative (ZMod n) →* H // Function.Injective f} ≃ {x : H // orderOf x = n} :=
  Equiv.ofBijective
    (fun f => ⟨f.1 (.ofAdd 1), by rw [(injective_iff (one_generates n) f.1).1 f.2, order_one]⟩)
    ⟨fun _ _ h => Subtype.ext (value_decides (one_generates n) (Subtype.ext_iff.1 h)), fun x => by
      obtain ⟨f, hf⟩ := (exists_iff (one_generates n) x.1).2
        (by rw [order_one]; exact orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq x.2))
      exact ⟨⟨f, (injective_iff (one_generates n) f).2 (by rw [hf, x.2, order_one])⟩, Subtype.ext hf⟩⟩

/-- The elements of order 4 among the symmetries of a square are the two quarter turns. -/
theorem order_four (x : DihedralGroup 4) : orderOf x = 4 ↔ x = .r 1 ∨ x = .r 3 := by
  have h : orderOf x = 4 ↔ x ^ 4 = 1 ∧ ¬ x ^ 2 = 1 := by
    constructor
    · intro o
      exact ⟨orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq o), fun k => by
        have := orderOf_dvd_of_pow_eq_one k
        rw [o] at this
        exact absurd this (by decide)⟩
    · rintro ⟨a, b⟩
      exact orderOf_eq_prime_pow (p := 2) (n := 1) b a
  rw [h]
  clear h
  revert x
  decide +kernel

/-- `dev.grp.homs.maps-from-cyclic.one-choice/count-the-maps`. The four numbers are 4, 7, 6 and 2. Also the
elements counted: the solutions of `8x = 0` modulo 12 are `0, 3, 6, 9`; a homomorphism from the integers may
send `1` to each element, and then it is known; the symmetries of a square with `x² = e` are the neutral
element, the half turn and the four reflections; those of order 4 are the two quarter turns. In every group
the homomorphisms from `ℤ/n` belong to the solutions of `xⁿ = e`, and the injective ones to the elements of
order `n`, by the value at `1`. -/
theorem count_the_maps :
    (Nat.card (ZMod 8 →+ ZMod 12) = 4 ∧
      Nat.card (ℤ →+ ZMod 7) = 7 ∧
      Nat.card (Multiplicative (ZMod 2) →* DihedralGroup 4) = 6 ∧
      Nat.card {f : Multiplicative (ZMod 4) →* DihedralGroup 4 // Function.Injective f} = 2) ∧
    Nat.card (DihedralGroup 4) = 8 ∧
    (∀ x : ZMod 12, 8 * x = 0 ↔ x = 0 ∨ x = 3 ∨ x = 6 ∨ x = 9) ∧
    (∀ y : ZMod 7, ∃! f : ℤ →+ ZMod 7, f 1 = y) ∧
    (∀ x : DihedralGroup 4, x ^ 2 = 1 ↔ x = 1 ∨ x = .r 2 ∨ ∃ i, x = .sr i) ∧
    (∀ x : DihedralGroup 4, orderOf x = 4 ↔ x = .r 1 ∨ x = .r 3) ∧
    (∀ (H : Type*) [Group H] (n : ℕ),
      (∀ x : H, x ^ n = 1 ↔ ∃! f : Multiplicative (ZMod n) →* H, f (.ofAdd 1) = x) ∧
      ∀ f : Multiplicative (ZMod n) →* H, Function.Injective f ↔ orderOf (f (.ofAdd 1)) = n) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, by decide, fun y => ?_, by decide +kernel, order_four,
    fun H _ n => ⟨fun x => ?_, fun f => ?_⟩⟩
  · rw [Nat.card_congr (AddMonoidHom.toMultiplicative.trans (solutions 8 (Multiplicative (ZMod 12))))]
    change Nat.card {x : ZMod 12 // 8 • x = 0} = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · rw [← Nat.card_congr (zmultiplesHom (ZMod 7)), Nat.card_zmod]
  · rw [Nat.card_congr (solutions 2 _), Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · rw [Nat.card_congr (injectives 4 _), Nat.card_congr (Equiv.subtypeEquivRight order_four),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · rw [DihedralGroup.nat_card]
  · exact ⟨zmultiplesHom _ y, by simp, fun f hf => AddMonoidHom.ext_int (by simpa using hf)⟩
  · have e := exists_iff (one_generates n) x
    rw [order_one] at e
    rw [← e]
    exact ⟨fun ⟨f, hf⟩ => ⟨f, hf, fun g hg => value_decides (one_generates n) (hg.trans hf.symm)⟩,
      fun ⟨f, hf, _⟩ => ⟨f, hf⟩⟩
  · rw [injective_iff (one_generates n) f, order_one]

/-! ### Is there another one? -/

/-- The order of a value divides the size of both groups. -/
theorem order_divides {G H : Type*} [Group G] [Group H] (f : G →* H) (x : G) :
    orderOf (f x) ∣ orderOf x ∧ orderOf (f x) ∣ Nat.card G ∧ orderOf (f x) ∣ Nat.card H :=
  ⟨orderOf_map_dvd f x, (orderOf_map_dvd f x).trans (orderOf_dvd_natCard x), orderOf_dvd_natCard _⟩

/-- If the two sizes have only the common divisor 1, every element goes to the neutral element. -/
theorem trivial_of_coprime {G H : Type*} [Group G] [Group H]
    (h : Nat.Coprime (Nat.card G) (Nat.card H)) (f : G →* H) (x : G) : f x = 1 :=
  orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h (order_divides f x).2.1 (order_divides f x).2.2)

/-- `dev.grp.homs.maps-from-cyclic.one-choice/sizes-force-triviality`. For all groups `G` and `H` with 9 and
10 elements, or with 15 and 28, every homomorphism sends all elements to the neutral element; so it does if `G`
has 6 elements and `H` is `ℤ`. For 8 and 12, and for 25 and 35, this is not so: from `ℤ/8` to `ℤ/12` one can
send `1` to `3`, and from `ℤ/25` to `ℤ/35` one can send `1` to `7`. Also: the order of `f x` divides the order
of `x` and both sizes, and in `ℤ` only `0` has finite order. -/
theorem sizes_force_triviality :
    (∀ (G H : Type*) [Group G] [Group H] (f : G →* H),
      (Nat.card G = 9 → Nat.card H = 10 → ∀ x, f x = 1) ∧
      (Nat.card G = 15 → Nat.card H = 28 → ∀ x, f x = 1) ∧
      ∀ x, orderOf (f x) ∣ orderOf x ∧ orderOf (f x) ∣ Nat.card G ∧ orderOf (f x) ∣ Nat.card H) ∧
    (∀ (G : Type*) [Group G] (f : G →* Multiplicative ℤ), Nat.card G = 6 → ∀ x, f x = 1) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] (f : G →* H),
      Nat.card G = 8 → Nat.card H = 12 → ∀ x, f x = 1) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] (f : G →* H),
      Nat.card G = 25 → Nat.card H = 35 → ∀ x, f x = 1) ∧
    (∃ f : ZMod 8 →+ ZMod 12, f 1 = 3) ∧ (∃ f : ZMod 25 →+ ZMod 35, f 1 = 7) ∧
    (∀ z : ℤ, IsOfFinAddOrder z ↔ z = 0) := by
  have int : ∀ z : ℤ, IsOfFinAddOrder z ↔ z = 0 := fun z => by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    constructor
    · rintro ⟨n, hn, h⟩
      rcases smul_eq_zero.1 h with h | h
      · omega
      · exact h
    · rintro rfl
      exact ⟨1, one_pos, by simp⟩
  have a : ∃ f : ZMod 8 →+ ZMod 12, f 1 = 3 := by
    obtain ⟨f, hf⟩ := (exists_iff (one_generates 8) (Multiplicative.ofAdd (3 : ZMod 12))).2
      (by rw [order_one]; decide)
    exact ⟨AddMonoidHom.toMultiplicative.symm f, hf⟩
  have b : ∃ f : ZMod 25 →+ ZMod 35, f 1 = 7 := by
    obtain ⟨f, hf⟩ := (exists_iff (one_generates 25) (Multiplicative.ofAdd (7 : ZMod 35))).2
      (by rw [order_one]; decide)
    exact ⟨AddMonoidHom.toMultiplicative.symm f, hf⟩
  refine ⟨fun G H _ _ f => ⟨fun g h => ?_, fun g h => ?_, order_divides f⟩, fun G _ f g x => ?_,
    fun no => ?_, fun no => ?_, a, b, int⟩
  · exact trivial_of_coprime (by rw [g, h]; decide) f
  · exact trivial_of_coprime (by rw [g, h]; decide) f
  · have fin : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have o : IsOfFinOrder (f x) := f.isOfFinOrder (isOfFinOrder_of_finite x)
    have o' : IsOfFinAddOrder (f x).toAdd := isOfFinOrder_ofAdd_iff.1 o
    exact Multiplicative.toAdd.injective ((int _).1 o')
  · obtain ⟨f, hf⟩ := a
    have := no _ _ (AddMonoidHom.toMultiplicative f) (Nat.card_zmod 8) (Nat.card_zmod 12) (.ofAdd 1)
    have h0 : f 1 = 0 := this
    rw [hf] at h0
    exact absurd h0 (by decide)
  · obtain ⟨f, hf⟩ := b
    have := no _ _ (AddMonoidHom.toMultiplicative f) (Nat.card_zmod 25) (Nat.card_zmod 35) (.ofAdd 1)
    have h0 : f 1 = 0 := this
    rw [hf] at h0
    exact absurd h0 (by decide)

/-! ### More than one equation -/

/-- If `xⁿ = e`, exponents only matter modulo `n`. -/
theorem reduce {H : Type*} [Group H] {x : H} {n : ℕ} (h : x ^ n = 1) (k : ℕ) : x ^ (k % n) = x ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, h, one_pow, mul_one]

/-- If `x² = y² = e` and `xy = yx`, then `(m, n) ↦ xᵐyⁿ` is a homomorphism on the pairs of residues
modulo 2. -/
def fromPairs {H : Type*} [Group H] (x y : H) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (h : x * y = y * x) :
    Multiplicative (ZMod 2 × ZMod 2) →* H where
  toFun p := x ^ p.toAdd.1.val * y ^ p.toAdd.2.val
  map_one' := by simp
  map_mul' p q := by
    have c : Commute x y := h
    have ex : x ^ (p.toAdd.1 + q.toAdd.1).val = x ^ (p.toAdd.1.val + q.toAdd.1.val) := by
      rw [ZMod.val_add, reduce hx]
    have ey : y ^ (p.toAdd.2 + q.toAdd.2).val = y ^ (p.toAdd.2.val + q.toAdd.2.val) := by
      rw [ZMod.val_add, reduce hy]
    change x ^ (p.toAdd.1 + q.toAdd.1).val * y ^ (p.toAdd.2 + q.toAdd.2).val = _
    rw [ex, ey, pow_add, pow_add]
    exact (c.pow_pow _ _).mul_mul_mul_comm _ _

/-- Let `V = {e, a, b, ab}` have four elements, with `a² = b² = e` and `ab = ba`. In any group there is
exactly one homomorphism from `V` with the values `x` and `y` at `a` and `b` if `x² = y² = e` and `xy = yx`,
and otherwise there is none. -/
theorem from_four {V H : Type*} [Group V] [Group H] {a b : V} (four : Nat.card V = 4)
    (all : ∀ v : V, v = 1 ∨ v = a ∨ v = b ∨ v = a * b) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hab : a * b = b * a) (x y : H) :
    ((∃ f : V →* H, f a = x ∧ f b = y) ↔ x ^ 2 = 1 ∧ y ^ 2 = 1 ∧ x * y = y * x) ∧
    ∀ f g : V →* H, f a = g a → f b = g b → f = g := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨f, rfl, rfl⟩
    exact ⟨by rw [← map_pow, ha, map_one], by rw [← map_pow, hb, map_one],
      by rw [← map_mul, hab, map_mul]⟩
  · rintro ⟨hx, hy, h⟩
    have finV : Finite V := Nat.finite_of_card_ne_zero (by omega)
    let n := fromPairs a b ha hb hab
    have na : n (.ofAdd (1, 0)) = a := by
      change a ^ 1 * b ^ 0 = a
      simp
    have nb : n (.ofAdd (0, 1)) = b := by
      change a ^ 0 * b ^ 1 = b
      simp
    have sur : Function.Surjective n := fun v => by
      rcases all v with rfl | rfl | rfl | rfl
      · exact ⟨1, map_one n⟩
      · exact ⟨_, na⟩
      · exact ⟨_, nb⟩
      · exact ⟨.ofAdd (1, 0) * .ofAdd (0, 1), by rw [map_mul, na, nb]⟩
    have bij : Function.Bijective n := by
      rw [Nat.bijective_iff_surjective_and_card]
      refine ⟨sur, ?_⟩
      rw [four]
      change Nat.card (ZMod 2 × ZMod 2) = 4
      simp
    let e := MulEquiv.ofBijective n bij
    have ea : e.symm a = .ofAdd (1, 0) := e.symm_apply_eq.2 na.symm
    have eb : e.symm b = .ofAdd (0, 1) := e.symm_apply_eq.2 nb.symm
    refine ⟨(fromPairs x y hx hy h).comp e.symm.toMonoidHom, ?_, ?_⟩
    · change fromPairs x y hx hy h (e.symm a) = x
      rw [ea]
      change x ^ 1 * y ^ 0 = x
      simp
    · change fromPairs x y hx hy h (e.symm b) = y
      rw [eb]
      change x ^ 0 * y ^ 1 = y
      simp
  · intro f g h k
    ext v
    rcases all v with rfl | rfl | rfl | rfl
    · rw [map_one, map_one]
    · exact h
    · exact k
    · rw [map_mul, map_mul, h, k]

/-- `dev.grp.homs.maps-from-cyclic.one-choice/pairs-in-s3`. For every group `V = {e, a, b, ab}` of four
elements with `a² = b² = e` and `ab = ba`: there are 16 pairs in `S₃` with `x² = y² = e`, there are 10
homomorphisms from `V` to `S₃`, and none of them is injective. Also: the solutions of `x² = e` are `e` and the
three swaps; two different swaps do not commute; the homomorphisms belong to the pairs with `x² = y² = e` and
`xy = yx`; with `x = e` there are four such pairs, and with `x` a swap the two with `y = e` and `y = x`; the
image of an injective homomorphism would have four elements, and 4 does not divide 6. Such a `V` exists. -/
theorem pairs_in_s3 :
    (∀ (V : Type*) [Group V] (a b : V), Nat.card V = 4 →
      (∀ v : V, v = 1 ∨ v = a ∨ v = b ∨ v = a * b) → a ^ 2 = 1 → b ^ 2 = 1 → a * b = b * a →
      Nat.card (V →* Perm (Fin 3)) = 10 ∧
      Nat.card {f : V →* Perm (Fin 3) // Function.Injective f} = 0 ∧
      (∀ x y : Perm (Fin 3),
        (∃! f : V →* Perm (Fin 3), f a = x ∧ f b = y) ↔ x ^ 2 = 1 ∧ y ^ 2 = 1 ∧ x * y = y * x) ∧
      ∀ f : V →* Perm (Fin 3), Function.Injective f → Nat.card f.range = 4) ∧
    Nat.card {p : Perm (Fin 3) × Perm (Fin 3) // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1} = 16 ∧
    (∀ x : Perm (Fin 3), x ^ 2 = 1 ↔ x = 1 ∨ x = c[0, 1] ∨ x = c[0, 2] ∨ x = c[1, 2]) ∧
    ([1, c[0, 1], c[0, 2], c[1, 2]] : List (Perm (Fin 3))).Nodup ∧
    (∀ x y : Perm (Fin 3), x ^ 2 = 1 → y ^ 2 = 1 → (x * y = y * x ↔ x = 1 ∨ y = 1 ∨ y = x)) ∧
    (Nat.card (Perm (Fin 3)) = 6 ∧ ¬ 4 ∣ 6) ∧
    (∃ a b : Multiplicative (ZMod 2 × ZMod 2), Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧
      (∀ v, v = 1 ∨ v = a ∨ v = b ∨ v = a * b) ∧ a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a * b = b * a) := by
  have six : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨fun V _ a b four all ha hb hab => ?_, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨six, by decide⟩, .ofAdd (1, 0), .ofAdd (0, 1), ?_, by decide, by decide,
    by decide, by decide⟩
  · have key := fun x y : Perm (Fin 3) => from_four four all ha hb hab x y
    have im : ∀ f : V →* Perm (Fin 3), Function.Injective f → Nat.card f.range = 4 := fun f i => by
      rw [← Nat.card_congr (MonoidHom.ofInjective i).toEquiv, four]
    refine ⟨?_, ?_, fun x y => ?_, im⟩
    · let F : (V →* Perm (Fin 3)) → {p : Perm (Fin 3) × Perm (Fin 3) //
          p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1 ∧ p.1 * p.2 = p.2 * p.1} :=
        fun f => ⟨(f a, f b), (key _ _).1.1 ⟨f, rfl, rfl⟩⟩
      have hF : Function.Bijective F := by
        constructor
        · intro f g h
          have h' : (f a, f b) = (g a, g b) := Subtype.ext_iff.1 h
          exact (key 1 1).2 f g (Prod.mk.inj h').1 (Prod.mk.inj h').2
        · rintro ⟨⟨x, y⟩, h⟩
          obtain ⟨f, rfl, rfl⟩ := (key x y).1.2 h
          exact ⟨f, rfl⟩
      rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide +kernel
    · have : IsEmpty {f : V →* Perm (Fin 3) // Function.Injective f} := ⟨fun f => by
        have d := Subgroup.card_subgroup_dvd_card f.1.range
        rw [im f.1 f.2, six] at d
        exact absurd d (by decide)⟩
      exact Nat.card_of_isEmpty
    · rw [← (key x y).1]
      exact ⟨fun ⟨f, hf, _⟩ => ⟨f, hf⟩, fun ⟨f, hf⟩ => ⟨f, hf, fun g hg =>
        (key x y).2 g f (hg.1.trans hf.1.symm) (hg.2.trans hf.2.symm)⟩⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · change Nat.card (ZMod 2 × ZMod 2) = 4
    simp

/-- The exponent `k` in `g = bᵏaᵉ`, for `a = (1 2)` and `b = (1 2 3)`. -/
def turn (g : Perm (Fin 3)) : ℕ :=
  if g = 1 ∨ g = c[0, 1] then 0 else if g = c[0, 1, 2] ∨ g = c[0, 1, 2] * c[0, 1] then 1 else 2

/-- The exponent `e` in `g = bᵏaᵉ`. -/
def flip (g : Perm (Fin 3)) : ℕ := if Perm.sign g = 1 then 0 else 1

/-- How the exponents of a product come from those of the factors. -/
theorem exponents : ∀ g h : Perm (Fin 3),
    turn (g * h) % 3 = (turn g + (1 + flip g) * turn h) % 3 ∧
    flip (g * h) % 2 = (flip g + flip h) % 2 := by decide +kernel

/-- What the drill calls known: if `x² = e`, `y³ = e` and `xy = y⁻¹x`, then `bᵏaᵉ ↦ yᵏxᵉ` is a homomorphism
on `S₃`. -/
def fromS3 {H : Type*} [Group H] (x y : H) (hx : x ^ 2 = 1) (hy : y ^ 3 = 1) (h : x * y = y⁻¹ * x) :
    Perm (Fin 3) →* H where
  toFun g := y ^ turn g * x ^ flip g
  map_one' := by
    have t : turn 1 = 0 := by decide
    have f : flip 1 = 0 := by decide
    rw [t, f, pow_zero, pow_zero, mul_one]
  map_mul' g k := by
    have inv : y⁻¹ = y ^ 2 := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ']
      exact hy
    have s : ∀ m : ℕ, x * y ^ m = y ^ (2 * m) * x := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, inv, ← mul_assoc, ← pow_add]
        rfl
    have swap : x ^ flip g * y ^ turn k = y ^ ((1 + flip g) * turn k) * x ^ flip g := by
      have c : flip g = 0 ∨ flip g = 1 := by unfold flip; split_ifs <;> simp
      rcases c with c | c <;> rw [c]
      · simp
      · rw [pow_one]
        exact s _
    obtain ⟨e1, e2⟩ := exponents g k
    rw [← reduce hy (turn (g * k)), e1, reduce hy, ← reduce hx (flip (g * k)), e2, reduce hx, pow_add,
      pow_add, mul_assoc, ← mul_assoc _ (x ^ flip g), ← swap]
    simp only [mul_assoc]

/-- The three equations are necessary and sufficient, in every group. -/
theorem s3_iff {H : Type*} [Group H] (x y : H) :
    (∃ f : Perm (Fin 3) →* H, f c[0, 1] = x ∧ f c[0, 1, 2] = y) ↔
      x ^ 2 = 1 ∧ y ^ 3 = 1 ∧ x * y = y⁻¹ * x := by
  constructor
  · rintro ⟨f, rfl, rfl⟩
    have p : (c[0, 1] : Perm (Fin 3)) ^ 2 = 1 := by decide +kernel
    have q : (c[0, 1, 2] : Perm (Fin 3)) ^ 3 = 1 := by decide +kernel
    have r : (c[0, 1] : Perm (Fin 3)) * c[0, 1, 2] = c[0, 1, 2]⁻¹ * c[0, 1] := by decide +kernel
    exact ⟨by rw [← map_pow, p, map_one], by rw [← map_pow, q, map_one],
      by rw [← map_mul, r, map_mul, map_inv]⟩
  · rintro ⟨hx, hy, h⟩
    refine ⟨fromS3 x y hx hy h, ?_, ?_⟩
    · have t : turn c[0, 1] = 0 := by decide +kernel
      have f : flip c[0, 1] = 1 := by decide +kernel
      change y ^ turn _ * x ^ flip _ = x
      rw [t, f, pow_zero, pow_one, one_mul]
    · have t : turn c[0, 1, 2] = 1 := by decide +kernel
      have f : flip c[0, 1, 2] = 0 := by decide +kernel
      change y ^ turn _ * x ^ flip _ = y
      rw [t, f, pow_zero, pow_one, mul_one]

/-- `dev.grp.homs.maps-from-cyclic.one-choice/three-equations`. With `a = (1 2)` and `b = (1 2 3)` in `S₃` the
three equations hold, and for every group, `x² = e`, `y³ = e` and `xy = y⁻¹x` are together necessary and
sufficient for a homomorphism from `S₃` with the values `x` and `y`. For `ℤ/6` under addition they say
`2x = 0`, `3y = 0` and `x + y = -y + x`, and leave exactly `x = 0` or `x = 3`, with `y = 0`. So there is one for
`(3, 0)` and `(0, 0)`, and none for `(3, 2)`, `(2, 0)` and `(0, 2)`. The pairs `(3, 2)` and `(0, 2)` fail only the
third equation, and `(2, 0)` fails the first. -/
theorem three_equations :
    ((c[0, 1] : Perm (Fin 3)) ^ 2 = 1 ∧ (c[0, 1, 2] : Perm (Fin 3)) ^ 3 = 1 ∧
      (c[0, 1] : Perm (Fin 3)) * c[0, 1, 2] = c[0, 1, 2]⁻¹ * c[0, 1]) ∧
    (∀ (H : Type*) [Group H] (x y : H),
      (∃ f : Perm (Fin 3) →* H, f c[0, 1] = x ∧ f c[0, 1, 2] = y) ↔
        x ^ 2 = 1 ∧ y ^ 3 = 1 ∧ x * y = y⁻¹ * x) ∧
    (∀ x y : ZMod 6,
      ((∃ f : Perm (Fin 3) →* Multiplicative (ZMod 6), f c[0, 1] = .ofAdd x ∧ f c[0, 1, 2] = .ofAdd y) ↔
        2 * x = 0 ∧ 3 * y = 0 ∧ x + y = -y + x) ∧
      (x + y = -y + x ↔ 2 * y = 0) ∧ (2 * y = 0 → 3 * y = 0 → y = 0) ∧ (2 * x = 0 ↔ x = 0 ∨ x = 3)) ∧
    (let ok := fun x y : ZMod 6 =>
      ∃ f : Perm (Fin 3) →* Multiplicative (ZMod 6), f c[0, 1] = .ofAdd x ∧ f c[0, 1, 2] = .ofAdd y
     ¬ ok 3 2 ∧ ok 3 0 ∧ ¬ ok 2 0 ∧ ok 0 0 ∧ ¬ ok 0 2) ∧
    (∀ x : ZMod 6, x = 3 ∨ x = 0 → 2 * x = 0 ∧ 3 * (2 : ZMod 6) = 0 ∧ x + 2 ≠ -2 + x) ∧
    2 * (2 : ZMod 6) ≠ 0 := by
  have rel : (c[0, 1] : Perm (Fin 3)) ^ 2 = 1 ∧ (c[0, 1, 2] : Perm (Fin 3)) ^ 3 = 1 ∧
      (c[0, 1] : Perm (Fin 3)) * c[0, 1, 2] = c[0, 1, 2]⁻¹ * c[0, 1] := by decide +kernel
  have add : ∀ x y : ZMod 6,
      (∃ f : Perm (Fin 3) →* Multiplicative (ZMod 6), f c[0, 1] = .ofAdd x ∧ f c[0, 1, 2] = .ofAdd y) ↔
        2 * x = 0 ∧ 3 * y = 0 ∧ x + y = -y + x := fun x y => by
    rw [s3_iff]
    change 2 • x = 0 ∧ 3 • y = 0 ∧ x + y = -y + x ↔ _
    rw [nsmul_eq_mul, nsmul_eq_mul]
    rfl
  refine ⟨rel, fun _ _ => s3_iff, fun x y => ⟨add x y, ?_⟩, ?_, by decide, by decide⟩
  · revert x y
    decide
  · simp only [add]
    decide

/-! ### Agreement on some integers -/

/-- `dev.grp.homs.maps-from-cyclic.one-choice/agree-on-integers`. For any two homomorphisms from `ℤ` to any
group: if they agree at 8 and 15, or at 6, 10 and 15, or at all numbers greater than 99, they are equal.
Agreement at 12 and 15, or at all multiples of 3, is not enough: the homomorphism `x ↦ x` into `ℤ/3` and the
one that sends everything to `0` agree at every multiple of 3 and differ at `1`. Also the reasons: two
homomorphisms that agree at two numbers agree at their sum and difference, those that agree at `1` are equal,
and `1` is reached as the explanation says. -/
theorem agree_on_integers :
    (∀ (H : Type*) [Group H] (f g : Multiplicative ℤ →* H),
      (f (.ofAdd 8) = g (.ofAdd 8) → f (.ofAdd 15) = g (.ofAdd 15) → f = g) ∧
      (f (.ofAdd 6) = g (.ofAdd 6) → f (.ofAdd 10) = g (.ofAdd 10) →
        f (.ofAdd 15) = g (.ofAdd 15) → f = g) ∧
      ((∀ n : ℤ, 99 < n → f (.ofAdd n) = g (.ofAdd n)) → f = g) ∧
      (∀ m n : ℤ, f (.ofAdd m) = g (.ofAdd m) → f (.ofAdd n) = g (.ofAdd n) →
        f (.ofAdd (m + n)) = g (.ofAdd (m + n)) ∧ f (.ofAdd (m - n)) = g (.ofAdd (m - n))) ∧
      (f (.ofAdd 1) = g (.ofAdd 1) → f = g)) ∧
    (∃ f g : Multiplicative ℤ →* Multiplicative (ZMod 3),
      (∀ n : ℤ, f (.ofAdd n) = .ofAdd (n : ZMod 3)) ∧ (∀ x, g x = 1) ∧
      f (.ofAdd 12) = g (.ofAdd 12) ∧ f (.ofAdd 15) = g (.ofAdd 15) ∧
      (∀ n : ℤ, 3 ∣ n → f (.ofAdd n) = g (.ofAdd n)) ∧
      f (.ofAdd 1) ≠ g (.ofAdd 1) ∧ f ≠ g) ∧
    ((2 * 8 - 15 : ℤ) = 1 ∧ (6 + 10 - 15 : ℤ) = 1 ∧ (101 - 100 : ℤ) = 1 ∧
      (3 : ℤ) ∣ 12 ∧ (3 : ℤ) ∣ 15) := by
  refine ⟨fun H _ f g => ?_, ?_, by decide⟩
  · have add : ∀ m n : ℤ, f (.ofAdd m) = g (.ofAdd m) → f (.ofAdd n) = g (.ofAdd n) →
        f (.ofAdd (m + n)) = g (.ofAdd (m + n)) := fun m n hm hn => by
      rw [ofAdd_add, map_mul, map_mul, hm, hn]
    have sub : ∀ m n : ℤ, f (.ofAdd m) = g (.ofAdd m) → f (.ofAdd n) = g (.ofAdd n) →
        f (.ofAdd (m - n)) = g (.ofAdd (m - n)) := fun m n hm hn => by
      rw [ofAdd_sub, map_div, map_div, hm, hn]
    have one : f (.ofAdd 1) = g (.ofAdd 1) → f = g := fun h => MonoidHom.ext_mint h
    exact ⟨fun a b => one (sub (8 + 8) 15 (add 8 8 a a) b),
      fun a b c => one (sub (6 + 10) 15 (add 6 10 a b) c),
      fun h => one (sub 101 100 (h 101 (by decide)) (h 100 (by decide))),
      fun m n hm hn => ⟨add m n hm hn, sub m n hm hn⟩, one⟩
  · let f : Multiplicative ℤ →* Multiplicative (ZMod 3) :=
      AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 3))
    have three : ∀ n : ℤ, 3 ∣ n → f (.ofAdd n) = 1 := fun n h =>
      congrArg Multiplicative.ofAdd ((ZMod.intCast_zmod_eq_zero_iff_dvd n 3).2 h)
    have ne : f (.ofAdd 1) ≠ 1 := by decide
    exact ⟨f, 1, fun _ => rfl, fun _ => rfl, three 12 (by decide), three 15 (by decide), three, ne,
      fun h => ne (DFunLike.congr_fun h _)⟩

end Arche.Drills.Items.OneChoice
