import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Arche.Drills.Items.ConjugateAndCounted
import Arche.Lessons.Characters.Paqb
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Certificates for the fixed drills of `dev.grp.sylow.simple-orders.what-a-number-forbids`. `ofOrder G n` is
the set of the subgroups of `G` with `n` elements, and `left n p` is the set of the numbers that the theorem on
the number of Sylow subgroups leaves for the order `n` and the prime `p`: the divisors of `n` without its powers
of `p` that are `1` modulo `p`. `IsSimpleGroup G` says that `G` has more than one element and no normal
subgroups except itself and `{e}`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.WhatANumberForbids

open Subgroup Equiv
open scoped Pointwise
open Arche.Drills.Items.BackInside (ofOrder)
open Arche.Drills.Items.ConjugateAndCounted (elements_of_order prime_left left left_list sylow_left)
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared (cosetsFaithful dvdFactorial memSome)

/-! ### Even and odd -/

/-- A permutation of order `2` that leaves nothing in its place consists of exchanges, half as many as there
are things; it is odd exactly if this number is odd. -/
theorem sign_exchanges {X : Type*} [Fintype X] [DecidableEq X] (s : Perm X) (o : orderOf s = 2)
    (h : ∀ x, s x ≠ x) : s.cycleType = Multiset.replicate (Fintype.card X / 2) 2 ∧
      Fintype.card X = 2 * (Fintype.card X / 2) ∧ Perm.sign s = (-1) ^ (Fintype.card X / 2) := by
  obtain ⟨n, hn⟩ := Perm.cycleType_prime_order (σ := s) (by rw [o]; exact Nat.prime_two)
  rw [o] at hn
  have full : s.cycleType.sum = Fintype.card X := by
    have := Perm.card_fixedPoints s
    have z : Fintype.card (Function.fixedPoints s) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun x => h x.1 x.2⟩
    have := Perm.sum_cycleType_le s
    omega
  have c : Fintype.card X = 2 * (n + 1) := by
    rw [← full, hn, Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have half : Fintype.card X / 2 = n + 1 := by omega
  refine ⟨by rw [half, hn], by omega, ?_⟩
  rw [Perm.sign_of_cycleType', hn, half, Multiset.map_replicate, Multiset.prod_replicate]
  norm_num

/-- Multiplication by an element `t` of order `2` leaves no element of the group in its place. -/
theorem translation {G : Type*} [Group G] [Fintype G] [DecidableEq G] (t : G) (o : orderOf t = 2) :
    (∀ x, t * x ≠ x) ∧ (Equiv.mulLeft t).cycleType = Multiset.replicate (Fintype.card G / 2) 2 ∧
      Fintype.card G = 2 * (Fintype.card G / 2) ∧
      Perm.sign (Equiv.mulLeft t) = (-1) ^ (Fintype.card G / 2) := by
  have n : t ≠ 1 := by rintro rfl; rw [orderOf_one] at o; omega
  have m : ∀ x, t * x ≠ x := fun x h => n (mul_eq_right.1 h)
  have q : t * t = 1 := by rw [← pow_two, ← o, pow_orderOf_eq_one]
  refine ⟨m, sign_exchanges _ (orderOf_eq_prime ?_ fun h => n ?_) m⟩
  · ext x
    change t * (t * x) = x
    rw [← mul_assoc, q, one_mul]
  · have := Perm.congr_fun h 1
    simpa using this

/-- If some element gives an odd permutation, the elements that give even ones form a normal subgroup of
index `2`; if none does, they are the whole group. -/
theorem even_part {G X : Type*} [Group G] [Fintype X] [DecidableEq X] (f : G →* Perm X) :
    ∃ E : Subgroup G, (∀ g, g ∈ E ↔ Perm.sign (f g) = 1) ∧ E.Normal ∧ (E.index = 1 ∨ E.index = 2) := by
  refine ⟨(Perm.sign.comp f).ker, fun g => Iff.rfl, inferInstance, ?_⟩
  have d : (Perm.sign.comp f).ker.index ∣ 2 := by
    rw [index_ker, ← show Nat.card ℤˣ = 2 by simp]
    exact card_subgroup_dvd_card _
  exact (Nat.dvd_prime Nat.prime_two).1 d

/-- A simple group in which not all elements commute has only even permutations. -/
theorem even_only {G X : Type*} [Group G] [IsSimpleGroup G] (nc : ¬ ∀ a b : G, a * b = b * a) [Fintype X]
    [DecidableEq X] (f : G →* Perm X) (g : G) : Perm.sign (f g) = 1 := by
  obtain ⟨E, hE, n, i⟩ := even_part f
  rcases n.eq_bot_or_eq_top with rfl | rfl
  · refine (nc fun a b => ?_).elim
    rw [index_bot] at i
    rcases i with i | i
    · have := (Nat.card_eq_one_iff_unique.1 i).1
      exact Subsingleton.elim _ _
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := isCyclic_of_prime_card i
      exact mul_comm' a b
  · exact (hE g).1 trivial

/-- A group whose order is twice an odd number has a normal subgroup of index `2`. -/
theorem twice_odd {G : Type*} [Group G] {u : ℕ} (h : Nat.card G = 2 * u) (o : Odd u) :
    ∃ E : Subgroup G, E.Normal ∧ E.index = 2 := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; have := o.pos; omega)
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (h ▸ dvd_mul_right 2 u)
  obtain ⟨E, hE, n, i⟩ := even_part (MulAction.toPermHom G G)
  refine ⟨E, n, i.resolve_left fun i => ?_⟩
  have m : t ∈ E := by rw [index_eq_one.1 i]; trivial
  have s := (translation t ht).2.2.2
  rw [← Nat.card_eq_fintype_card, h, Nat.mul_div_cancel_left _ two_pos, o.neg_one_pow] at s
  have e : Perm.sign (Equiv.mulLeft t) = 1 := (hE t).1 m
  rw [e] at s
  revert s; decide

/-! ### Too few to move -/

/-- A finite simple group in which not all elements commute has at least `60` elements. -/
theorem at_least_sixty {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (nc : ¬ ∀ a b : G, a * b = b * a) : 60 ≤ Nat.card G := by
  by_contra! lt
  have two : ∀ p q a b : ℕ, p.Prime → q.Prime → Nat.card G ≠ p ^ a * q ^ b := fun p q a b hp hq h =>
    nc (IsSimpleGroup.comm_iff_isSolvable.2 (Arche.Lessons.Characters.Paqb.paqb hp hq G h))
  have odd : ∀ u, Odd u → 1 < u → Nat.card G ≠ 2 * u := fun u o l h => by
    obtain ⟨E, n, i⟩ := twice_odd h o
    rcases n.eq_bot_or_eq_top with rfl | rfl
    · rw [index_bot] at i; omega
    · rw [index_top] at i; omega
  have key : ∀ n < 60, 0 < n → n = 2 * 15 ∨ n = 2 * 21 ∨ ∃ p ∈ [2, 3, 5, 7], ∃ a ∈ List.range 6,
      ∃ q ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59], ∃ b ∈ List.range 3,
        n = p ^ a * q ^ b := by decide +kernel
  have primes : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59], p.Prime := by
    decide +kernel
  have small : ∀ p ∈ [2, 3, 5, 7], p.Prime := by decide +kernel
  rcases key _ lt Nat.card_pos with h | h | ⟨p, hp, a, -, q, hq, b, -, h⟩
  · exact odd 15 (by decide) (by norm_num) h
  · exact odd 21 (by decide) (by norm_num) h
  · exact two p q a b (small p hp) (primes q hq) h

/-- Drill `dev.grp.sylow.simple-orders.what-a-number-forbids/index-four`. The answer is no. The explanation: if
a finite simple group has a subgroup of index `4`, only `e` leaves the four cosets in place, the group is
isomorphic to a subgroup of the permutations of four things, and its order divides `24`; but a finite simple
group in which not all elements commute has at least `60` elements. -/
theorem index_four :
    (¬ ∃ (G : Type*) (_ : Group G) (_ : Finite G), IsSimpleGroup G ∧ (¬ ∀ a b : G, a * b = b * a) ∧
      ∃ H : Subgroup G, H.index = 4) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G] (H : Subgroup G), H.index = 4 →
      (∀ g : G, (∀ c : G ⧸ H, g • c = c) → g = 1) ∧
      (∃ K : Subgroup (Perm (Fin 4)), Nonempty (G ≃* K)) ∧ Nat.card G ∣ 24) ∧
    ∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G], (¬ ∀ a b : G, a * b = b * a) → 60 ≤ Nat.card G := by
  refine ⟨?_, fun G _ _ _ H i => ?_, fun G _ _ _ nc => at_least_sixty nc⟩
  · rintro ⟨G, _, _, _, nc, H, i⟩
    have d := dvdFactorial H (by omega)
    rw [i] at d
    have := Nat.le_of_dvd (by decide) d
    have := at_least_sixty nc
    have : Nat.factorial 4 = 24 := rfl
    omega
  · have inj := cosetsFaithful H (by omega)
    have e : G ⧸ H ≃ Fin 4 := Finite.equivFinOfCardEq (by rw [← index_eq_card, i])
    let f : G →* Perm (Fin 4) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
    have fi : Function.Injective f := e.permCongrHom.injective.comp inj
    refine ⟨fun g hg => inj ?_, ⟨f.range, ⟨MonoidHom.ofInjective fi⟩⟩, ?_⟩
    · rw [map_one]
      exact Equiv.ext hg
    · have d := dvdFactorial H (by omega)
      rw [i] at d
      exact d

/-! ### Too many to fit -/

/-- The full powers of the primes in the orders that occur here. -/
theorem exact_power (n p k : ℕ) (hp : p.Prime) (hn : n ≠ 0) (a : p ^ k ∣ n) (b : ¬ p ^ (k + 1) ∣ n) :
    n.factorization p = k := by
  rw [hp.pow_dvd_iff_le_factorization hn] at a b
  omega

/-- Drill `dev.grp.sylow.simple-orders.what-a-number-forbids/order-380`. The theorem leaves `1` and `20` for the
prime `19`, and `1` and `76` for the prime `5`. In every group of order `380` one of these numbers of subgroups
occurs, `20` subgroups of order `19` have `360` elements of order `19`, and `76` subgroups of order `5` have
`304` elements of order `5`. Both together do not fit, so for one of the two primes there is only one subgroup,
and it is normal. -/
theorem order_380 :
    (left 380 19 = {1, 20} ∧ left 380 5 = {1, 76} ∧ 20 * 18 = 360 ∧ 76 * 4 = 304 ∧ 380 < 360 + 304) ∧
    ∀ (G : Type*) [Group G], Nat.card G = 380 →
      ((ofOrder G 19).ncard = 1 ∨ (ofOrder G 19).ncard = 20) ∧
      ((ofOrder G 19).ncard ≠ 1 → (ofOrder G 19).ncard = 20 ∧ {x : G | orderOf x = 19}.ncard = 360) ∧
      ((ofOrder G 5).ncard = 1 ∨ (ofOrder G 5).ncard = 76) ∧
      ((ofOrder G 5).ncard ≠ 1 → (ofOrder G 5).ncard = 76 ∧ {x : G | orderOf x = 5}.ncard = 304) ∧
      ∃ T : Subgroup G, T.Normal ∧ (Nat.card T = 19 ∨ Nat.card T = 5) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have l19 : left 380 19 = {1, 20} := by
    rw [show 380 = 19 ^ 1 * 20 by norm_num, left_list 19 1 20 (by norm_num) (by norm_num),
      show (Nat.divisors 20).filter (· % 19 = 1 % 19) = {1, 20} by decide +kernel]
    simp
  have l5 : left 380 5 = {1, 76} := by
    rw [show 380 = 5 ^ 1 * 76 by norm_num, left_list 5 1 76 (by norm_num) (by norm_num),
      show (Nat.divisors 76).filter (· % 5 = 1 % 5) = {1, 76} by decide +kernel]
    simp
  refine ⟨⟨l19, l5, by norm_num, by norm_num, by norm_num⟩, fun G _ c => ?_⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have f19 : (Nat.card G).factorization 19 = 1 := by
    rw [c]; exact exact_power _ _ 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f5 : (Nat.card G).factorization 5 = 1 := by
    rw [c]; exact exact_power _ _ 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a := (prime_left f19).2
  have b := (prime_left f5).2
  rw [c, l19] at a
  rw [c, l5] at b
  have a : (ofOrder G 19).ncard = 1 ∨ (ofOrder G 19).ncard = 20 := a
  have b : (ofOrder G 5).ncard = 1 ∨ (ofOrder G 5).ncard = 76 := b
  have ea := elements_of_order (G := G) 19
  have eb := elements_of_order (G := G) 5
  have alone : ∀ n, (ofOrder G n).ncard = 1 → ∃ T : Subgroup G, T.Normal ∧ Nat.card T = n := by
    intro n h
    obtain ⟨T, hT⟩ := Set.ncard_eq_one.1 h
    have m : T ∈ ofOrder G n := by rw [hT]; rfl
    refine ⟨T, ⟨fun x hx g => ?_⟩, m⟩
    have k : T.map (MulAut.conj g).toMonoidHom ∈ ofOrder G n :=
      (card_map_of_injective (MulAut.conj g).injective).trans m
    rw [hT] at k
    have k : T.map (MulAut.conj g).toMonoidHom = T := k
    rw [← k]
    exact ⟨x, hx, rfl⟩
  refine ⟨a, fun n => ⟨a.resolve_left n, by rw [ea, a.resolve_left n]⟩, b,
    fun n => ⟨b.resolve_left n, by rw [eb, b.resolve_left n]⟩, ?_⟩
  rcases a with a | a
  · obtain ⟨T, n, h⟩ := alone 19 a
    exact ⟨T, n, .inl h⟩
  rcases b with b | b
  · obtain ⟨T, n, h⟩ := alone 5 b
    exact ⟨T, n, .inr h⟩
  exfalso
  rw [a] at ea
  rw [b] at eb
  have dis : Disjoint {x : G | orderOf x = 19} {x : G | orderOf x = 5} :=
    Set.disjoint_left.2 fun x h k => by
      have h : orderOf x = 19 := h
      have k : orderOf x = 5 := k
      omega
  have u := Set.ncard_union_eq dis
  have le := Set.ncard_le_card ({x : G | orderOf x = 19} ∪ {x : G | orderOf x = 5})
  omega

/-! ### Do they overlap? -/

/-- In a group with `20` elements the subgroups of order `4` contain together the elements `g` with `g⁴ = e`,
and if these are not four, there are five such subgroups. -/
theorem order_twenty {G : Type*} [Group G] (c : Nat.card G = 20) :
    (∀ g : G, (∃ T ∈ ofOrder G 4, g ∈ T) ↔ g ^ 4 = 1) ∧
      ({g : G | g ^ 4 = 1}.ncard ≠ 4 → (ofOrder G 4).ncard = 5) ∧
      ∀ T ∈ ofOrder G 4, ∃ S : Sylow 2 G, S.toSubgroup = T := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f : (Nat.card G).factorization 2 = 2 := by
    rw [c]; exact exact_power _ _ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have syl : ∀ T : Subgroup G, T ∈ ofOrder G 4 ↔ ∃ S : Sylow 2 G, S.toSubgroup = T := fun T => by
    rw [CutAndDivide.sylow_iff, f]; rfl
  have mem : ∀ g : G, (∃ T ∈ ofOrder G 4, g ∈ T) ↔ g ^ 4 = 1 := by
    intro g
    constructor
    · rintro ⟨T, hT, hg⟩
      have hT : Nat.card T = 4 := hT
      exact orderOf_dvd_iff_pow_eq_one.1 (hT ▸ T.orderOf_dvd_natCard hg)
    · intro h
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).1 (orderOf_dvd_of_pow_eq_one h)
      obtain ⟨S, hS⟩ := memSome (p := 2) hk
      exact ⟨S, (syl _).2 ⟨S, rfl⟩, hS⟩
  have e : ofOrder G 4 = Set.range (fun S : Sylow 2 G => S.toSubgroup) := Set.ext syl
  have n : (ofOrder G 4).ncard = Nat.card (Sylow 2 G) := by
    rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ fun A B => Sylow.ext, Set.ncard_univ]
  refine ⟨mem, fun h => ?_, fun T => (syl T).1⟩
  have l := sylow_left G 2
  rw [c, show 20 = 2 ^ 2 * 5 by norm_num, left_list 2 2 5 (by norm_num) (by norm_num),
    show (Nat.divisors 5).filter (· % 2 = 1 % 2) = {1, 5} by decide +kernel] at l
  have l : Nat.card (Sylow 2 G) = 1 ∨ Nat.card (Sylow 2 G) = 5 := by simpa using l
  rw [n]
  refine l.resolve_left fun one => h ?_
  rw [← n] at one
  obtain ⟨T, hT⟩ := Set.ncard_eq_one.1 one
  have m : T ∈ ofOrder G 4 := by rw [hT]; rfl
  have k : {g : G | g ^ 4 = 1} = T := by
    ext g
    rw [Set.mem_ofPred_eq, ← mem g, hT]
    simp
  rw [k]
  exact m

/-- The maps `x ↦ ax + b` modulo `5` with `a ≠ 0`. -/
def affine : Subgroup (Perm (ZMod 5)) where
  carrier := {s | ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, s x = a * x + b}
  one_mem' := ⟨1, 0, by decide, by decide⟩
  mul_mem' := by
    rintro s t ⟨a, b, ha, hs⟩ ⟨c, d, hc, ht⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun x => by rw [Perm.mul_apply, ht, hs]; ring⟩
  inv_mem' := by
    rintro s ⟨a, b, ha, hs⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun x => ?_⟩
    rw [Perm.inv_eq_iff_eq, hs]
    field_simp
    ring

instance : DecidablePred (· ∈ affine) := fun s =>
  inferInstanceAs (Decidable (∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, s x = a * x + b))

/-- The numbers for the maps `x ↦ ax + b` modulo `5`. -/
theorem affine_numbers : Nat.card affine = 20 ∧ {g : affine | g ^ 4 = 1}.ncard = 16 ∧
    {g : affine | g ≠ 1 ∧ g ^ 4 = 1}.ncard = 15 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · rw [Set.ncard_eq_toFinset_card']; decide +kernel
  · rw [Set.ncard_eq_toFinset_card']; decide +kernel

open DihedralGroup in
/-- Drill `dev.grp.sylow.simple-orders.what-a-number-forbids/five-of-order-four`. The answer is no. The
symmetries of a polygon with ten sides form a group with `20` elements and five subgroups of order `4`. The half
turn `r 5` lies in all five, each of them has two reflections besides, and only `11` elements other than `e` lie
in one of them. The maps `x ↦ ax + b` modulo `5` with `a ≠ 0` form a group with `20` elements, five subgroups of
order `4`, and `15` such elements. -/
theorem five_of_order_four :
    (¬ ∀ (G : Type) [Group G], Nat.card G = 20 → (ofOrder G 4).ncard = 5 →
      {g : G | g ≠ 1 ∧ ∃ T ∈ ofOrder G 4, g ∈ T}.ncard = 15) ∧
    (Nat.card (DihedralGroup 10) = 20 ∧ (ofOrder (DihedralGroup 10) 4).ncard = 5 ∧
      (∀ T ∈ ofOrder (DihedralGroup 10) 4, r 5 ∈ T ∧ {i | sr i ∈ T}.ncard = 2 ∧
        ∀ g ∈ T, g = 1 ∨ g = r 5 ∨ ∃ i, g = sr i) ∧
      {g : DihedralGroup 10 | g ≠ 1 ∧ ∃ T ∈ ofOrder (DihedralGroup 10) 4, g ∈ T}.ncard = 11) ∧
    (Nat.card affine = 20 ∧ (ofOrder affine 4).ncard = 5 ∧
      {g : affine | g ≠ 1 ∧ ∃ T ∈ ofOrder affine 4, g ∈ T}.ncard = 15) := by
  have cD : Nat.card (DihedralGroup 10) = 20 := by rw [DihedralGroup.nat_card]
  obtain ⟨m, five, syl⟩ := order_twenty cD
  obtain ⟨cA, a16, a15⟩ := affine_numbers
  obtain ⟨m', five', -⟩ := order_twenty cA
  have n12 : {g : DihedralGroup 10 | g ^ 4 = 1}.ncard = 12 := by
    rw [Set.ncard_eq_toFinset_card']; decide +kernel
  have n11 : {g : DihedralGroup 10 | g ≠ 1 ∧ ∃ T ∈ ofOrder (DihedralGroup 10) 4, g ∈ T}.ncard = 11 := by
    simp only [m]
    rw [Set.ncard_eq_toFinset_card']; decide +kernel
  have five := five (by omega)
  refine ⟨fun h => ?_, ⟨cD, five, fun T hT => ?_, n11⟩, cA, five' (by omega), by simp only [m']; exact a15⟩
  · have := h (DihedralGroup 10) cD five
    omega
  have shape : ∀ g ∈ T, g = 1 ∨ g = r 5 ∨ ∃ i, g = sr i := fun g hg => by
    have key : ∀ g : DihedralGroup 10, g ^ 4 = 1 → g = 1 ∨ g = r 5 ∨ ∃ i, g = sr i := by decide +kernel
    exact key g ((m g).1 ⟨T, hT, hg⟩)
  have half : r 5 ∈ T := by
    obtain ⟨R, hR, h⟩ := (m (r 5)).2 (by decide)
    obtain ⟨S, rfl⟩ := syl T hT
    obtain ⟨Q, rfl⟩ := syl R hR
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (DihedralGroup 10) Q S
    have key : ∀ g : DihedralGroup 10, g * r 5 * g⁻¹ = r 5 := by decide +kernel
    exact ⟨r 5, h, key g⟩
  refine ⟨half, ?_, shape⟩
  have e : (T : Set (DihedralGroup 10)) = insert 1 (insert (r 5) (sr '' {i | sr i ∈ T})) := by
    ext g
    constructor
    · intro hg
      rcases shape g hg with rfl | rfl | ⟨i, rfl⟩
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨i, hg, rfl⟩)]
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      exacts [one_mem T, half, hi]
  have n : (T : Set (DihedralGroup 10)).ncard = 4 := hT
  rw [e, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_image_of_injective] at n
  · omega
  · intro i j h; exact sr.inj h
  · rintro ⟨i, -, h⟩; cases h
  · rintro (h | ⟨i, -, h⟩)
    · revert h; decide
    · revert h; revert i; decide

/-! ### Even or odd? -/

/-- The orders of the drill `odd-translations`. -/
def order : Fin 5 → ℕ := ![10, 12, 18, 24, 30]

/-- Drill `dev.grp.sylow.simple-orders.what-a-number-forbids/odd-translations`. For every group of the given
order and every element `t` of order `2` in it, `x ↦ tx` is odd exactly for `10`, `18` and `30`. No `x` is equal
to `tx`, the permutation consists of exchanges, and their number is half the order: `5`, `6`, `9`, `12`, `15`.
Every group of such an order has an element of order `2`. -/
theorem odd_translations :
    (∀ (i : Fin 5) (G : Type*) [Group G] [Fintype G] [DecidableEq G] (t : G), Nat.card G = order i →
      orderOf t = 2 →
        (Perm.sign (Equiv.mulLeft t) = -1 ↔ i = 0 ∨ i = 2 ∨ i = 4) ∧ (∀ x, t * x ≠ x) ∧
        (Equiv.mulLeft t).cycleType = Multiset.replicate (![5, 6, 9, 12, 15] i) 2) ∧
    ∀ (i : Fin 5) (G : Type*) [Group G], Nat.card G = order i → ∃ t : G, orderOf t = 2 := by
  refine ⟨fun i G _ _ _ t c o => ?_, fun i G _ c => ?_⟩
  · obtain ⟨m, e, -, s⟩ := translation t o
    rw [← Nat.card_eq_fintype_card, c] at e s
    refine ⟨?_, m, ?_⟩
    · have key : ∀ i : Fin 5, (-1 : ℤˣ) ^ (order i / 2) = -1 ↔ i = 0 ∨ i = 2 ∨ i = 4 := by decide
      rw [s]
      exact key i
    · have key : ∀ i : Fin 5, order i / 2 = ![5, 6, 9, 12, 15] i := by decide
      rw [e, key i]
  · have key : ∀ i : Fin 5, order i ≠ 0 ∧ 2 ∣ order i := by decide
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [c]; exact (key i).1)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact exists_prime_orderOf_dvd_card' 2 (by rw [c]; exact (key i).2)

/-- Drill `dev.grp.sylow.simple-orders.what-a-number-forbids/all-even`. The answer is yes, for every finite
simple group in which not all elements commute and every action on a finite set. The explanation: for every group,
the elements that give even permutations form a normal subgroup of index `1` or `2`; and a group with two
elements is abelian. -/
theorem all_even :
    (∀ (G X : Type*) [Group G] [Finite G] [IsSimpleGroup G] [Fintype X] [DecidableEq X] [MulAction G X],
      (¬ ∀ a b : G, a * b = b * a) → ∀ g : G, Perm.sign (MulAction.toPerm (β := X) g) = 1) ∧
    (∀ (G X : Type*) [Group G] [Fintype X] [DecidableEq X] [MulAction G X],
      ∃ E : Subgroup G, (∀ g, g ∈ E ↔ Perm.sign (MulAction.toPerm (β := X) g) = 1) ∧ E.Normal ∧
        (E.index = 1 ∨ E.index = 2)) ∧
    ∀ (G : Type*) [Group G], Nat.card G = 2 → ∀ a b : G, a * b = b * a := by
  refine ⟨fun G X _ _ _ _ _ _ nc g => even_only nc (MulAction.toPermHom G X) g,
    fun G X _ _ _ _ => even_part (MulAction.toPermHom G X), fun G _ c a b => ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := isCyclic_of_prime_card c
  exact mul_comm' a b

/-! ### Which argument? -/

/-- The orders of the drill `one-is-forced`. -/
def number : Fin 5 → ℕ := ![63, 72, 84, 90, 100]

/-- What the theorem leaves for the orders of the drill `one-is-forced`. -/
theorem lists : left 63 3 = {1, 7} ∧ left 63 7 = {1} ∧ left 72 2 = {1, 3, 9} ∧ left 72 3 = {1, 4} ∧
    left 84 7 = {1} ∧ left 90 2 = {1, 3, 5, 9, 15, 45} ∧ left 90 3 = {1, 10} ∧ left 90 5 = {1, 6} ∧
    left 100 5 = {1} := by
  have key : ∀ p a m : ℕ, ∀ s : Finset ℕ, p.Prime → ¬ p ∣ m → (m.divisors.filter (· % p = 1 % p)) = s →
      left (p ^ a * m) p = s := fun p a m s hp h e => by rw [left_list p a m hp h, e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using key 3 2 7 {1, 7} (by norm_num) (by norm_num) (by decide +kernel)
  · simpa using key 7 1 9 {1} (by norm_num) (by norm_num) (by decide +kernel)
  · simpa using key 2 3 9 {1, 3, 9} (by norm_num) (by norm_num) (by decide +kernel)
  · simpa using key 3 2 8 {1, 4} (by norm_num) (by norm_num) (by decide +kernel)
  · simpa using key 7 1 12 {1} (by norm_num) (by norm_num) (by decide +kernel)
  · simpa using key 2 1 45 {1, 3, 5, 9, 15, 45} (by norm_num) (by norm_num) (by decide +kernel)
  · simpa using key 3 2 10 {1, 10} (by norm_num) (by norm_num) (by decide +kernel)
  · simpa using key 5 1 18 {1, 6} (by norm_num) (by norm_num) (by decide +kernel)
  · simpa using key 5 2 4 {1} (by norm_num) (by norm_num) (by decide +kernel)

/-- Drill `dev.grp.sylow.simple-orders.what-a-number-forbids/one-is-forced`. For some prime that divides the
order the theorem leaves only the number `1` exactly for `63`, `84` and `100`. For `63` and `84` the prime `7`
has this property, for `100` the prime `5`. For `72` the numbers for `2` and `3` can be `3` and `4`, and for `90`
the numbers for `2`, `3` and `5` can be `3`, `10` and `6`, as far as the theorem tells. In every finite group the
number of Sylow `p`-subgroups is among those that are left. -/
theorem one_is_forced :
    (∀ i : Fin 5, (∃ p : ℕ, p.Prime ∧ p ∣ number i ∧ left (number i) p = {1}) ↔ i = 0 ∨ i = 2 ∨ i = 4) ∧
    (left 63 7 = {1} ∧ left 84 7 = {1} ∧ left 100 5 = {1}) ∧
    (3 ∈ left 72 2 ∧ 4 ∈ left 72 3 ∧ 3 ∈ left 90 2 ∧ 10 ∈ left 90 3 ∧ 6 ∈ left 90 5) ∧
    (Nat.divisors 9 = {1, 3, 9} ∧ (Nat.divisors 8).filter (· % 3 = 1) = {1, 4}) ∧
    ∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], Nat.card (Sylow p G) ∈ left (Nat.card G) p := by
  obtain ⟨-, a63, a72, b72, a84, a90, b90, c90, a100⟩ := lists
  have m1 : 3 ∈ left 72 2 := by rw [a72]; simp
  have m2 : 4 ∈ left 72 3 := by rw [b72]; simp
  have m3 : 3 ∈ left 90 2 := by rw [a90]; simp
  have m4 : 10 ∈ left 90 3 := by rw [b90]; simp
  have m5 : 6 ∈ left 90 5 := by rw [c90]; simp
  have no : ∀ {n p k : ℕ}, k ∈ left n p → k ≠ 1 → left n p ≠ {1} := fun h n e => n (by rw [e] at h; exact h)
  have p72 : ∀ p : ℕ, p.Prime → p ∣ 72 → p = 2 ∨ p = 3 := fun p hp d => by
    rw [show 72 = 2 ^ 3 * 3 ^ 2 by norm_num, hp.dvd_mul] at d
    exact d.imp (fun h => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
      fun h => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h)
  have p90 : ∀ p : ℕ, p.Prime → p ∣ 90 → p = 2 ∨ p = 3 ∨ p = 5 := fun p hp d => by
    rw [show 90 = 2 * (3 ^ 2 * 5) by norm_num, hp.dvd_mul, hp.dvd_mul] at d
    exact d.imp (fun h => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h) fun h => h.imp
      (fun h => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h))
      fun h => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h
  refine ⟨fun i => ?_, ⟨a63, a84, a100⟩, ⟨m1, m2, m3, m4, m5⟩, ⟨by decide +kernel, by decide +kernel⟩,
    fun G _ _ p _ => sylow_left G p⟩
  fin_cases i
  · exact iff_of_true ⟨7, by norm_num, by decide, a63⟩ (by decide)
  · refine iff_of_false ?_ (by decide)
    rintro ⟨p, hp, d, h⟩
    rcases p72 p hp d with rfl | rfl
    exacts [no m1 (by norm_num) h, no m2 (by norm_num) h]
  · exact iff_of_true ⟨7, by norm_num, by decide, a84⟩ (by decide)
  · refine iff_of_false ?_ (by decide)
    rintro ⟨p, hp, d, h⟩
    rcases p90 p hp d with rfl | rfl | rfl
    exacts [no m3 (by norm_num) h, no m4 (by norm_num) h, no m5 (by norm_num) h]
  · exact iff_of_true ⟨5, by norm_num, by decide, a100⟩ (by decide)

end Arche.Drills.Items.WhatANumberForbids
