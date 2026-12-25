import Arche.Developments.SylowAllNormalProductOfItsSylows.Check01
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.sylow.all-normal.product-of-its-sylows`.
`ProductOfSylows G` says that `G` is the direct product of its Sylow subgroups: for each choice of one Sylow
subgroup for each prime divisor of the order there is an isomorphism from their direct product to `G` that is
the inclusion on each factor. `P.map (MulAut.conj g)` is `gPg⁻¹`, and `⊤` is the whole group. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ProductOfSylows

open Subgroup Equiv
open Arche.Developments.SylowAllNormalProductOfItsSylows.Check01 (ProductOfSylows product_of_normal
  commute_of_product)

/-! ### The product of the parts -/

/-- A group whose order is the square of a prime is abelian. -/
theorem abelian_of_square {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (h : Nat.card G = p ^ 2) (x y : G) :
    x * y = y * x := by
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq h
  exact mul_comm' x y

/-- Drill `dev.grp.sylow.all-normal.product-of-its-sylows/order-thirty-six`. In every group of order `36` with a
normal subgroup `A` of order `4` and a normal subgroup `B` of order `9`, any two elements commute. The steps:
`(a, b) ↦ ab` is an isomorphism from `A × B` to `G`, and every group whose order is the square of a prime is
abelian. Such a group exists. -/
theorem order_thirty_six :
    (∀ (G : Type*) [Group G] (A B : Subgroup G), Nat.card G = 36 → Nat.card A = 4 → Nat.card B = 9 →
      A.Normal → B.Normal →
      (∀ x y : G, x * y = y * x) ∧ ∃ e : A × B ≃* G, ∀ (a : A) (b : B), e (a, b) = a * b) ∧
    (∀ (H : Type*) [Group H] (p : ℕ), p.Prime → Nat.card H = p ^ 2 → ∀ x y : H, x * y = y * x) ∧
    ∃ (G : Type) (_ : Group G) (A B : Subgroup G), Nat.card G = 36 ∧ Nat.card A = 4 ∧ Nat.card B = 9 ∧
      A.Normal ∧ B.Normal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun G _ A B cG cA cB nA nB => ?_, fun H _ p hp h => ?_, ?_⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have dis : Disjoint A B :=
      IsPGroup.disjoint_of_coprime (IsPGroup.of_card (p := 2) (n := 2) cA)
        (IsPGroup.of_card (p := 3) (n := 2) cB) (by decide)
    have com : ∀ (a : A) (b : B), Commute (a : G) b := fun a b =>
      commute_of_normal_of_disjoint A B nA nB dis _ _ a.2 b.2
    let f : A × B →* G := A.subtype.noncommCoprod B.subtype com
    have inj : Function.Injective f := by
      refine (injective_iff_map_eq_one f).2 fun x hx => ?_
      have hx : (x.1 : G) * x.2 = 1 := hx
      have := mul_injective_of_disjoint dis (a₁ := x) (a₂ := 1) (by simpa using hx)
      exact this
    have bij : Function.Bijective f :=
      (Nat.bijective_iff_injective_and_card f).2 ⟨inj, by rw [Nat.card_prod, cA, cB, cG]⟩
    refine ⟨fun x y => ?_, MulEquiv.ofBijective f bij, fun a b => rfl⟩
    obtain ⟨u, rfl⟩ := bij.2 x
    obtain ⟨v, rfl⟩ := bij.2 y
    rw [← map_mul, ← map_mul]
    exact congrArg f (Prod.ext (abelian_of_square 2 cA _ _) (abelian_of_square 3 cB _ _))
  · have : Fact p.Prime := ⟨hp⟩
    exact abelian_of_square p h
  · refine ⟨Multiplicative (ZMod 4) × Multiplicative (ZMod 9), inferInstance, (⊤ : Subgroup _).prod ⊥,
      (⊥ : Subgroup _).prod ⊤, ?_, ?_, ?_, inferInstance, inferInstance⟩
    · simp
    · rw [Nat.card_congr (prodEquiv _ _).toEquiv]; simp
    · rw [Nat.card_congr (prodEquiv _ _).toEquiv]; simp

/-- Counting the elements of a given order. -/
theorem count_order {G : Type*} [Group G] [Fintype G] [DecidableEq G] (n : ℕ) (hn : 0 < n) :
    {x : G | orderOf x = n}.ncard =
      (Finset.univ.filter fun x : G => x ^ n = 1 ∧ ∀ m < n, 0 < m → x ^ m ≠ 1).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [orderOf_eq_iff hn]

/-- The counts of the next theorem in the group of order `3` that consists of the numbers modulo `3`. -/
theorem counts_modulo_three :
    {x : DihedralGroup 4 × Multiplicative (ZMod 3) | orderOf x = 2}.ncard = 5 ∧
    {x : DihedralGroup 4 × Multiplicative (ZMod 3) | orderOf x = 3}.ncard = 2 ∧
    {x : DihedralGroup 4 × Multiplicative (ZMod 3) | orderOf x = 6}.ncard = 10 ∧
    {x : DihedralGroup 4 × Multiplicative (ZMod 3) | orderOf x = 12}.ncard = 4 ∧
    {x : Multiplicative (ZMod 3) | orderOf x = 3}.ncard = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [count_order _ (by decide)] <;> decide +kernel

/-- Drill `dev.grp.sylow.all-normal.product-of-its-sylows/orders-in-the-product`. `DihedralGroup 4` is the group
of the eight symmetries of a square. It has five elements of order `2` and two of order `4`. For every group `T`
of order `3`: it has two elements of order `3`, the order of a pair is the product of the two orders, and the
product has `5`, `2`, `10` and `4` elements of orders `2`, `3`, `6` and `12`. -/
theorem orders_in_the_product (T : Type*) [Group T] (hT : Nat.card T = 3) :
    ({x : DihedralGroup 4 × T | orderOf x = 2}.ncard = 5 ∧
      {x : DihedralGroup 4 × T | orderOf x = 3}.ncard = 2 ∧
      {x : DihedralGroup 4 × T | orderOf x = 6}.ncard = 10 ∧
      {x : DihedralGroup 4 × T | orderOf x = 12}.ncard = 4) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧ {x : DihedralGroup 4 | orderOf x = 2}.ncard = 5 ∧
      {x : DihedralGroup 4 | orderOf x = 4}.ncard = 2 ∧ {t : T | orderOf t = 3}.ncard = 2) ∧
    ∀ x : DihedralGroup 4 × T, orderOf x = orderOf x.1 * orderOf x.2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : T ≃* Multiplicative (ZMod 3) := mulEquivOfPrimeCardEq (p := 3) hT (by simp)
  have move : ∀ {A B : Type _} [Group A] [Group B] (f : A ≃* B) (n : ℕ),
      {x : A | orderOf x = n}.ncard = {x : B | orderOf x = n}.ncard := fun f n => by
    rw [← Set.ncard_image_of_injective _ f.injective]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (f.orderOf_eq x).trans hx
    · intro hy
      exact ⟨f.symm y, (f.symm.orderOf_eq y).trans hy, f.apply_symm_apply y⟩
  let f : DihedralGroup 4 × T ≃* DihedralGroup 4 × Multiplicative (ZMod 3) := (MulEquiv.refl _).prodCongr e
  have cD : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  obtain ⟨c2, c3, c6, c12, c⟩ := counts_modulo_three
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨cD, ?_, ?_, ?_⟩, fun x => ?_⟩
  · rw [move f]; exact c2
  · rw [move f]; exact c3
  · rw [move f]; exact c6
  · rw [move f]; exact c12
  · rw [count_order 2 (by decide)]; decide +kernel
  · rw [count_order 4 (by decide)]; decide +kernel
  · rw [move e]; exact c
  · rw [Prod.orderOf]
    refine Nat.Coprime.lcm_eq_mul (Nat.Coprime.of_dvd (orderOf_dvd_natCard x.1) (orderOf_dvd_natCard x.2) ?_)
    rw [cD, hT]; decide

/-! ### Above the normaliser -/

/-- Drill `dev.grp.sylow.all-normal.product-of-its-sylows/contains-and-normal`. In every finite group `G`, a normal
subgroup `H` that contains every `g` with `gSg⁻¹ = S`, for a Sylow subgroup `S`, is `G`. The steps, for each `g`:
`S` and `gSg⁻¹` lie in `H` and are Sylow subgroups of `H`, some `h` in `H` carries `gSg⁻¹` to `S`, and for every
such `h` the element `hg` carries `S` to itself and lies in `H`. -/
theorem contains_and_normal (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G)
    (H : Subgroup G) (hH : H.Normal)
    (h : ∀ g : G, S.toSubgroup.map (MulAut.conj g).toMonoidHom = S → g ∈ H) :
    H = ⊤ ∧ ∀ g : G,
      (∃ A B : Sylow p H, A.toSubgroup.map H.subtype = S ∧
        B.toSubgroup.map H.subtype = S.toSubgroup.map (MulAut.conj g).toMonoidHom) ∧
      (∃ x ∈ H, (S.toSubgroup.map (MulAut.conj g).toMonoidHom).map (MulAut.conj x).toMonoidHom = S) ∧
      ∀ x ∈ H, (S.toSubgroup.map (MulAut.conj g).toMonoidHom).map (MulAut.conj x).toMonoidHom = S →
        S.toSubgroup.map (MulAut.conj (x * g)).toMonoidHom = S ∧ x * g ∈ H := by
  have le : S.toSubgroup ≤ H := fun s hs => h s (mem_normalizer_iff_map_conj_eq.1 (le_normalizer hs))
  have le' : ∀ g : G, (g • S).toSubgroup ≤ H := by
    rintro g _ ⟨s, hs, rfl⟩
    exact hH.conj_mem s (le hs) g
  have key : ∀ g : G,
      (∃ A B : Sylow p H, A.toSubgroup.map H.subtype = S ∧
        B.toSubgroup.map H.subtype = S.toSubgroup.map (MulAut.conj g).toMonoidHom) ∧
      (∃ x ∈ H, (S.toSubgroup.map (MulAut.conj g).toMonoidHom).map (MulAut.conj x).toMonoidHom = S) ∧
      ∀ x ∈ H, (S.toSubgroup.map (MulAut.conj g).toMonoidHom).map (MulAut.conj x).toMonoidHom = S →
        S.toSubgroup.map (MulAut.conj (x * g)).toMonoidHom = S ∧ x * g ∈ H := by
    intro g
    refine ⟨⟨S.subtype le, (g • S).subtype (le' g), map_subgroupOf_eq_of_le le,
      map_subgroupOf_eq_of_le (le' g)⟩, ?_, fun x _ e => ?_⟩
    · obtain ⟨x, hx⟩ := MulAction.exists_smul_eq H ((g • S).subtype (le' g)) (S.subtype le)
      refine ⟨x, x.2, ?_⟩
      have := congrArg (fun T : Sylow p H => T.toSubgroup.map H.subtype) hx
      refine Eq.trans ?_ (this.trans (map_subgroupOf_eq_of_le le))
      change _ = (((g • S).toSubgroup.subgroupOf H).map (MulAut.conj x).toMonoidHom).map H.subtype
      change ((g • S).toSubgroup).map (MulAut.conj (x : G)).toMonoidHom = _
      have c : H.subtype.comp (MulAut.conj x).toMonoidHom =
          (MulAut.conj (x : G)).toMonoidHom.comp H.subtype := rfl
      rw [map_map, c, ← map_map, map_subgroupOf_eq_of_le (le' g)]
    · have c : (MulAut.conj (x * g)).toMonoidHom =
          (MulAut.conj x).toMonoidHom.comp (MulAut.conj g).toMonoidHom := by rw [map_mul]; rfl
      have k : S.toSubgroup.map (MulAut.conj (x * g)).toMonoidHom = S := by rw [c, ← map_map, e]
      exact ⟨k, h _ k⟩
  refine ⟨(eq_top_iff' H).2 fun g => ?_, key⟩
  obtain ⟨-, ⟨x, hx, e⟩, k⟩ := key g
  exact (H.mul_mem_cancel_left hx).1 (k x hx e).2

/-! ### Five ways to say it -/

/-- If in a group of order `12` two elements with fourth power `e` have a product whose fourth power is not `e`,
the group has exactly three subgroups of order `4`. -/
theorem three_of_order_four {G : Type*} [Group G] (c : Nat.card G = 12) (x y : G) (hx : x ^ 4 = 1)
    (hy : y ^ 4 = 1) (hxy : (x * y) ^ 4 ≠ 1) : {T : Subgroup G | Nat.card T = 4}.ncard = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have f : (Nat.card G).factorization 2 = 2 := by
    have a := (Nat.prime_two.pow_dvd_iff_le_factorization (n := 12) (k := 2) (by decide)).1 (by decide)
    have b := mt (Nat.prime_two.pow_dvd_iff_le_factorization (n := 12) (k := 3) (by decide)).2 (by decide)
    rw [c]; omega
  have card : ∀ S : Sylow 2 G, Nat.card S = 4 := fun S => by rw [S.card_eq_multiplicity, f]; rfl
  have e : {T : Subgroup G | Nat.card T = 4} = Set.range (fun S : Sylow 2 G => S.toSubgroup) := by
    ext T
    constructor
    · intro hT
      exact ⟨Sylow.ofCard T (by rw [f]; exact hT), rfl⟩
    · rintro ⟨S, rfl⟩
      exact card S
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ fun A B => Sylow.ext, Set.ncard_univ]
  have S : Sylow 2 G := default
  have d : Nat.card (Sylow 2 G) ∣ 3 := by
    have a := S.card_dvd_index
    have b := card_mul_index S.toSubgroup
    have k : Nat.card S.toSubgroup = 4 := card S
    rw [k, c] at b
    rwa [show S.toSubgroup.index = 3 by omega] at a
  refine ((Nat.dvd_prime Nat.prime_three).1 d).resolve_left fun one => hxy ?_
  have : Subsingleton (Sylow 2 G) := (Nat.card_eq_one_iff_unique.1 one).1
  have mem : ∀ z : G, z ^ 4 = 1 → z ∈ S := fun z hz => by
    have pz : IsPGroup 2 (zpowers z) := by
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).1 (orderOf_dvd_of_pow_eq_one hz)
      exact IsPGroup.of_card ((Nat.card_zpowers z).trans hk)
    obtain ⟨R, hR⟩ := pz.exists_le_sylow
    rw [Subsingleton.elim S R]
    exact hR (mem_zpowers z)
  have := pow_card_eq_one' (x := (⟨x * y, mul_mem (mem x hx) (mem y hy)⟩ : S.toSubgroup))
  rw [card S] at this
  exact congrArg Subtype.val this

/-- Drill `dev.grp.sylow.all-normal.product-of-its-sylows/tests-for-order-twelve`. A group of order `12` is the
direct product of its Sylow subgroups if every maximal subgroup is normal, if there is an element of order `12`,
and if every subgroup is normal. It need not be if there is an element of order `6`, nor if every subgroup of order
`2` is normal. The explanation: in every finite group in which all maximal subgroups are normal, all Sylow
subgroups are; an element of order `12` generates the group, and the group is abelian; the group of the twelve
symmetries of a regular hexagon has an element of order `6` and exactly three subgroups of order `4`; and there is
a group of order `12`, generated by `a` of order `6` and `b` with `b² = a³` and `bab⁻¹ = a⁻¹`, with only one element
of order `2` and exactly three subgroups of order `4`. The last two are not direct products of their Sylow
subgroups. -/
theorem tests_for_order_twelve :
    (∀ (G : Type*) [Group G], Nat.card G = 12 →
      ((∀ M : Subgroup G, IsCoatom M → M.Normal) → ProductOfSylows G) ∧
      ((∃ x : G, orderOf x = 12) → ProductOfSylows G) ∧
      ((∀ K : Subgroup G, K.Normal) → ProductOfSylows G) ∧
      ∀ x : G, orderOf x = 12 → zpowers x = ⊤ ∧ ∀ y z : G, y * z = z * y) ∧
    (¬ ∀ (G : Type) [Group G], Nat.card G = 12 → (∃ x : G, orderOf x = 6) → ProductOfSylows G) ∧
    (¬ ∀ (G : Type) [Group G], Nat.card G = 12 → (∀ K : Subgroup G, Nat.card K = 2 → K.Normal) →
      ProductOfSylows G) ∧
    (∀ (G : Type*) [Group G] [Finite G], (∀ M : Subgroup G, IsCoatom M → M.Normal) →
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), P.toSubgroup.Normal) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧ orderOf (.r 1 : DihedralGroup 6) = 6 ∧
      {T : Subgroup (DihedralGroup 6) | Nat.card T = 4}.ncard = 3 ∧ ¬ ProductOfSylows (DihedralGroup 6)) ∧
    ∃ (G : Type) (_ : Group G) (a b : G), Nat.card G = 12 ∧ orderOf a = 6 ∧ b ^ 2 = a ^ 3 ∧
      b * a * b⁻¹ = a⁻¹ ∧ Subgroup.closure {a, b} = ⊤ ∧ (∃! z : G, orderOf z = 2) ∧
      (∀ K : Subgroup G, Nat.card K = 2 → K.Normal) ∧
      {T : Subgroup G | Nat.card T = 4}.ncard = 3 ∧ ¬ ProductOfSylows G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cD : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have cQ : Nat.card (QuaternionGroup 3) = 12 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have oD : orderOf (.r 1 : DihedralGroup 6) = 6 := DihedralGroup.orderOf_r_one
  have nD : ¬ ProductOfSylows (DihedralGroup 6) := fun h => by
    have := (commute_of_product h (x := .sr 0) (y := .r 2) (by
      rw [orderOf_eq_prime (p := 2) (by decide) (by decide),
        orderOf_eq_prime (p := 3) (by decide) (by decide)]; decide)).eq
    revert this; decide
  have ob : orderOf (.xa 0 : QuaternionGroup 3) = 4 := QuaternionGroup.orderOf_xa 0
  have nQ : ¬ ProductOfSylows (QuaternionGroup 3) := fun h => by
    have := (commute_of_product h (x := .xa 0) (y := .a 2) (by
      rw [ob, orderOf_eq_prime (p := 3) (by decide) (by decide)]; decide)).eq
    revert this; decide
  have sq : ∀ x : QuaternionGroup 3, x ^ 2 = 1 → x = 1 ∨ x = .a 3 := by decide
  have two : ∀ K : Subgroup (QuaternionGroup 3), Nat.card K = 2 → K.Normal := fun K hK => ⟨fun x hx g => by
    have h : x ^ 2 = 1 := by
      have := pow_card_eq_one' (x := (⟨x, hx⟩ : K))
      rw [hK] at this
      exact congrArg Subtype.val this
    have c : ∀ g : QuaternionGroup 3, g * x * g⁻¹ = x := by
      rcases sq x h with rfl | rfl <;> decide
    rwa [c g]⟩
  refine ⟨fun G _ c => ?_, fun h => nD (h _ cD ⟨_, oD⟩), fun h => nQ (h _ cQ two),
    fun G _ _ h p _ P => P.normal_of_all_max_subgroups_normal h,
    ⟨cD, oD, three_of_order_four cD (.sr 0) (.sr 1) (by decide) (by decide) (by decide), nD⟩,
    QuaternionGroup 3, inferInstance, .a 1, .xa 0, cQ, QuaternionGroup.orderOf_a_one, by decide, by decide, ?_,
    ⟨.a 3, orderOf_eq_prime (by decide) (by decide), fun z hz => ?_⟩, two,
    three_of_order_four cQ (.xa 0) (.xa 1) (by decide) (by decide) (by decide), nQ⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have gen : ∀ x : G, orderOf x = 12 → zpowers x = ⊤ ∧ ∀ y z : G, y * z = z * y := fun x hx => by
      have t : zpowers x = ⊤ := eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hx, c])
      refine ⟨t, fun y z => ?_⟩
      obtain ⟨i, rfl⟩ : y ∈ zpowers x := t ▸ mem_top y
      obtain ⟨j, rfl⟩ : z ∈ zpowers x := t ▸ mem_top z
      exact ((Commute.refl x).zpow_zpow i j).eq
    refine ⟨fun h => product_of_normal fun p _ P => P.normal_of_all_max_subgroups_normal h, ?_,
      fun h => product_of_normal fun p _ P => h _, gen⟩
    rintro ⟨x, hx⟩
    refine product_of_normal fun p _ P => ⟨fun y hy g => ?_⟩
    rwa [(gen x hx).2 g y, mul_inv_cancel_right]
  · refine (eq_top_iff' _).2 fun x => ?_
    have ha : (.a 1 : QuaternionGroup 3) ∈ Subgroup.closure {(.a 1 : QuaternionGroup 3), .xa 0} :=
      subset_closure (.inl rfl)
    have hb : (.xa 0 : QuaternionGroup 3) ∈ Subgroup.closure {(.a 1 : QuaternionGroup 3), .xa 0} :=
      subset_closure (.inr rfl)
    have w : ∀ x : QuaternionGroup 3, ∃ i : Fin 6, ∃ j : Fin 2, x = .xa 0 ^ j.1 * .a 1 ^ i.1 := by decide
    obtain ⟨i, j, rfl⟩ := w x
    exact mul_mem (pow_mem hb _) (pow_mem ha _)
  · refine (sq z (hz ▸ pow_orderOf_eq_one z)).resolve_left ?_
    rintro rfl
    rw [orderOf_one] at hz
    omega

/-! ### Come back inside `N` -/

/-- Drill `dev.grp.sylow.all-normal.product-of-its-sylows/only-one-inside`. If a normal subgroup `N` of a finite group
`G` has only one Sylow `p`-subgroup `P`, then `P` is normal in `G`. The steps, for each `g`: `gPg⁻¹` lies in
`N`, has the order of `P`, is a Sylow `p`-subgroup of `N`, and is `P`. In general a normal subgroup `P` of a normal
subgroup `N` need not be normal in the whole group: the example is in the group of the symmetries of a square. -/
theorem only_one_inside :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G), N.Normal → ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p N),
      (∀ Q : Sylow p N, Q = P) → (P.toSubgroup.map N.subtype).Normal ∧
      ∀ g : G, (P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom ≤ N ∧
        Nat.card ((P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom) = Nat.card P ∧
        (∃ Q : Sylow p N, Q.toSubgroup.map N.subtype =
          (P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom) ∧
        (P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom = P.toSubgroup.map N.subtype) ∧
    ∃ P N : Subgroup (DihedralGroup 4), P ≤ N ∧ N.Normal ∧ (P.subgroupOf N).Normal ∧ ¬ P.Normal := by
  refine ⟨fun G _ _ N nN p _ P one => ?_, ?_⟩
  · have key : ∀ g : G, (P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom ≤ N ∧
        Nat.card ((P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom) = Nat.card P ∧
        (∃ Q : Sylow p N, Q.toSubgroup.map N.subtype =
          (P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom) ∧
        (P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom = P.toSubgroup.map N.subtype := by
      intro g
      have e : ((MulAut.conjNormal g : MulAut N) • P).toSubgroup.map N.subtype =
          (P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom := by
        change (P.toSubgroup.map (MulAut.conjNormal g : MulAut N).toMonoidHom).map N.subtype = _
        rw [map_map, map_map]
        rfl
      refine ⟨e ▸ map_subtype_le _, ?_, ⟨_, e⟩, by rw [← e, one (_ • P)]⟩
      rw [card_map_of_injective (MulAut.conj g).injective, card_map_of_injective N.subtype_injective]
    refine ⟨⟨fun x hx g => ?_⟩, key⟩
    rw [← (key g).2.2.2]
    exact ⟨x, hx, rfl⟩
  · have mem : ∀ x : DihedralGroup 4, x ∈ centralizer {(.sr 0 : DihedralGroup 4)} ↔
        .sr 0 * x = x * .sr 0 := fun x => mem_centralizer_singleton_iff.trans eq_comm
    refine ⟨zpowers (.sr 0), centralizer {.sr 0}, ?_, ⟨fun x hx g => ?_⟩, ⟨fun x hx g => ?_⟩, fun h => ?_⟩
    · rw [zpowers_le, mem]
    · rw [mem] at *; revert x g; decide
    · obtain ⟨k, hk⟩ := hx
      have hk : (.sr 0 : DihedralGroup 4) ^ k = x := hk
      have c : Commute (g : DihedralGroup 4) x := hk ▸ Commute.zpow_right ((mem _).1 g.2).symm k
      refine ⟨k, hk.trans ?_⟩
      change (x : DihedralGroup 4) = g * x * (g : DihedralGroup 4)⁻¹
      rw [c.eq, mul_inv_cancel_right]
    · obtain ⟨k, hk⟩ := h.conj_mem _ (mem_zpowers _) (.r 1)
      have hk : (.sr 0 : DihedralGroup 4) ^ k = .r 1 * .sr 0 * (.r 1)⁻¹ := hk
      have c := (Commute.refl (.sr 0 : DihedralGroup 4)).zpow_right k
      have s : ∀ x : DihedralGroup 4, x = .r 1 * .sr 0 * (.r 1)⁻¹ → x ≠ 1 ∧ x ≠ .sr 0 := by decide
      obtain ⟨n1, n2⟩ := s _ hk
      have two : (.sr 0 : DihedralGroup 4) ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · exact n1 (by rw [zpow_mul, two, one_zpow])
      · exact n2 (by rw [zpow_add, zpow_mul, two, one_zpow, one_mul, zpow_one])

/-! ### What the parts leave out -/

/-- The definition of `ProductOfSylows`, with a name for the order. -/
theorem product_named {G : Type*} [Group G] (h : ProductOfSylows G) (n : ℕ) (hn : Nat.card G = n)
    (P : ∀ p : n.primeFactors, Sylow p G) : ∃ e : (∀ p, P p) ≃* G, ∀ p (x : P p), e (Pi.mulSingle p x) = x := by
  subst hn
  exact h P

/-- In any two groups of order `6` the Sylow subgroups for the same prime are isomorphic: their orders are equal, and
`1` or a prime. -/
theorem parts_of_six {G H : Type*} [Group G] [Group H] (cG : Nat.card G = 6) (cH : Nat.card H = 6) (p : ℕ)
    [hp : Fact p.Prime] (P : Sylow p G) (Q : Sylow p H) : Nonempty (P ≃* Q) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have cP := P.card_eq_multiplicity
  have cQ := Q.card_eq_multiplicity
  rw [cG] at cP
  rw [cH] at cQ
  have le : (6 : ℕ).factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one (by decide)).1 (by
      rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.squarefree_mul (by decide)]
      exact ⟨Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩) p
  interval_cases h : (6 : ℕ).factorization p
  · rw [pow_zero] at cP cQ
    have := (Nat.card_eq_one_iff_unique.1 cP).1
    have := (Nat.card_eq_one_iff_unique.1 cQ).1
    exact ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩⟩
  · rw [pow_one] at cP cQ
    exact ⟨mulEquivOfPrimeCardEq cP cQ⟩

/-- Drill `dev.grp.sylow.all-normal.product-of-its-sylows/same-parts`. Two finite groups of the same order, each the
direct product of its Sylow subgroups, are isomorphic if for each prime their Sylow subgroups are. More exactly,
isomorphisms `f p` between chosen Sylow subgroups `P p` and `Q p`, one for each prime divisor `p` of the order, are
together the restrictions of one isomorphism of the groups. Without the condition on products this fails: the cyclic
group of order `6` and the group of permutations of three things have the same order and isomorphic Sylow subgroups
for each prime, and are not isomorphic; the second is not a direct product of its Sylow subgroups. -/
theorem same_parts :
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H], Nat.card G = Nat.card H →
      ProductOfSylows G → ProductOfSylows H →
      ((∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G) (Q : Sylow p H), Nonempty (P ≃* Q)) → Nonempty (G ≃* H)) ∧
      ∀ (P : ∀ p : (Nat.card G).primeFactors, Sylow p G) (Q : ∀ p : (Nat.card G).primeFactors, Sylow p H)
        (f : ∀ p, P p ≃* Q p), ∃ F : G ≃* H, ∀ p (x : P p), F x = f p x) ∧
    Nat.card (Multiplicative (ZMod 6)) = 6 ∧ Nat.card (Perm (Fin 3)) = 6 ∧
    (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p (Multiplicative (ZMod 6))) (Q : Sylow p (Perm (Fin 3))),
      Nonempty (P ≃* Q)) ∧
    ¬ Nonempty (Multiplicative (ZMod 6) ≃* Perm (Fin 3)) ∧ ¬ ProductOfSylows (Perm (Fin 3)) := by
  have c1 : Nat.card (Multiplicative (ZMod 6)) = 6 := by simp
  have c2 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  refine ⟨fun G H _ _ _ _ c hG hH => ?_, c1, c2, fun p _ P Q => parts_of_six c1 c2 p P Q, ?_, fun h => ?_⟩
  · have glue : ∀ (P : ∀ p : (Nat.card G).primeFactors, Sylow p G)
        (Q : ∀ p : (Nat.card G).primeFactors, Sylow p H) (f : ∀ p, P p ≃* Q p),
        ∃ F : G ≃* H, ∀ p (x : P p), F x = f p x := by
      intro P Q f
      obtain ⟨u, hu⟩ := product_named hG _ rfl P
      obtain ⟨v, hv⟩ := product_named hH _ c.symm Q
      refine ⟨(u.symm.trans (MulEquiv.piCongrRight f)).trans v, fun p x => ?_⟩
      have a : u.symm x = Pi.mulSingle p x := by rw [← hu p x, u.symm_apply_apply]
      have b : MulEquiv.piCongrRight f (Pi.mulSingle p x) = Pi.mulSingle p (f p x) :=
        funext fun q => Pi.apply_mulSingle (fun q => f q) (fun q => map_one (f q)) p x q
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, a, b, hv]
    refine ⟨fun iso => ?_, glue⟩
    have pr : ∀ p : (Nat.card G).primeFactors, Fact (p : ℕ).Prime := fun p =>
      ⟨Nat.prime_of_mem_primeFactors p.2⟩
    obtain ⟨F, -⟩ := glue (fun p => default) (fun p => default) fun p => (iso p _ _).some
    exact ⟨F⟩
  · rintro ⟨e⟩
    have a : swap (0 : Fin 3) 1 * swap 1 2 = swap 1 2 * swap 0 1 :=
      e.symm.injective (by rw [map_mul, map_mul, mul_comm])
    revert a; decide
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have := (commute_of_product h (x := swap 0 1) (y := swap 0 1 * swap 1 2) (by
      rw [orderOf_eq_prime (p := 2) (by decide) (by decide),
        orderOf_eq_prime (p := 3) (by decide) (by decide)]; decide)).eq
    revert this; decide

end Arche.Drills.Items.ProductOfSylows
