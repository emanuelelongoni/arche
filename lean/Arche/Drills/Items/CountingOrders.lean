import Arche.Drills.Items.TwentyAndTwentyEight
import Arche.Drills.Items.TwoRunsPSquaredQ
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Quaternion
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Certificates for the drills of
`library/drills/dev.grp.classification.order-statistics.counting-orders.yaml`, and for the claim `m1`
of the reading. For `n > 0`, `C n` is the cyclic group with `n` elements, the residues modulo `n` written
multiplicatively. For `n ≥ 3`, `DihedralGroup n` is the group of the `2n` symmetries of a regular polygon
with `n` corners, with the turns `r i` and the reflections `sr i`. `QuaternionGroup 2` is `Q₈`, see `q8`, and
`QuaternionGroup 3` is the dicyclic group with `12` elements. `count G n` is the number of elements
of order `n` in `G`. All these numbers are values of `Nat.card`, which is the number of elements for a finite
set and `0` for an infinite one. -/

set_option autoImplicit false

namespace Arche.Drills.Items.CountingOrders

open TwentyAndTwentyEight (count count_congr Split powers powers_apply powers_inj)
open TwoRunsPSquaredQ (C order_sq)
open scoped Quaternion

/-! ### Tools for counting -/

/-- For a given positive `n`, the powers up to `n` show whether the order is `n`. -/
theorem order_iff {G : Type*} [Group G] {n : ℕ} (hn : 0 < n) (g : G) :
    orderOf g = n ↔ g ^ n = 1 ∧ ∀ m ∈ Finset.range n, 0 < m → g ^ m ≠ 1 := by
  rw [orderOf_eq_iff hn]
  simp

/-- The number of elements of order `n` as a finite count. -/
theorem count_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ} (hn : 0 < n) :
    count G n = (Finset.univ.filter fun g : G =>
      g ^ n = 1 ∧ ∀ m ∈ Finset.range n, 0 < m → g ^ m ≠ 1).card := by
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [order_iff hn]

/-- The squares of a group. -/
def squares (G : Type*) [Group G] : Set G := {s | ∃ x, s = x ^ 2}

/-- The number of pairs `(x, y)` with `xy = yx`, for a finite group; `0` if there are infinitely many. -/
noncomputable def commuting (G : Type*) [Group G] : ℕ :=
  Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1}

/-! ### The quaternions -/

/-- Equality of quaternions with integer coordinates is decided coordinate by coordinate. -/
instance : DecidableEq ℍ[ℤ] := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    QuaternionAlgebra.ext_iff.symm

/-- The quaternion `i`. -/
def qi : ℍ[ℤ] := ⟨0, 1, 0, 0⟩
/-- The quaternion `j`. -/
def qj : ℍ[ℤ] := ⟨0, 0, 1, 0⟩
/-- The quaternion `k`. -/
def qk : ℍ[ℤ] := ⟨0, 0, 0, 1⟩

/-- `QuaternionGroup 2` inside the quaternions: `aⁿ` is `iⁿ`, and `x aⁿ` is `j iⁿ`. -/
def q8 : QuaternionGroup 2 →* ℍ[ℤ] where
  toFun
    | .a n => qi ^ n.val
    | .xa n => qj * qi ^ n.val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

/-- `QuaternionGroup 2` is the group `{±1, ±i, ±j, ±k}` of quaternions, with `a² = -1`. -/
theorem q8_model : Function.Injective q8 ∧
    Set.range q8 = {1, -1, qi, -qi, qj, -qj, qk, -qk} ∧ q8 (.a 2) = -1 ∧
    qi ^ 2 = -1 ∧ qj ^ 2 = -1 ∧ qk ^ 2 = -1 ∧ qi * qj = qk ∧ qj * qi = -qk := by
  refine ⟨by unfold Function.Injective; decide +kernel, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide +kernel
  · rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨.a 0, by decide +kernel⟩, ⟨.a 2, by decide +kernel⟩, ⟨.a 1, by decide +kernel⟩,
      ⟨.a 3, by decide +kernel⟩, ⟨.xa 0, by decide +kernel⟩, ⟨.xa 2, by decide +kernel⟩,
      ⟨.xa 3, by decide +kernel⟩, ⟨.xa 1, by decide +kernel⟩]

/-- The centre of `D₄` and that of `Q₈` have two elements. -/
theorem centres : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 ∧
    Nat.card (Subgroup.center (QuaternionGroup 2)) = 2 := by
  constructor
  · rw [Nat.card_congr (Equiv.subtypeEquivRight fun z => Subgroup.mem_center_iff),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · rw [Nat.card_congr (Equiv.subtypeEquivRight fun z => Subgroup.mem_center_iff),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel

/-- `D₄` has five elements of order `2` and `Q₈` has one. -/
theorem involutions_eight : count (DihedralGroup 4) 2 = 5 ∧ count (QuaternionGroup 2) 2 = 1 := by
  rw [count_eq two_pos, count_eq two_pos]
  decide +kernel

/-! ### What is a reason? -/

/-- Every finite group can be written with permutations and with invertible matrices. -/
theorem two_ways (G : Type*) [Group G] [Finite G] :
    ∃ (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)))
      (M : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)),
      Nonempty (G ≃* P) ∧ Nonempty (G ≃* M) ∧ Nonempty (P ≃* M) := by
  let f : G →* Equiv.Perm (Fin (Nat.card G)) :=
    (Finite.equivFin G).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
  have hf : Function.Injective f :=
    (Finite.equivFin G).permCongrHom.injective.comp MulAction.toPerm_injective
  let g : Equiv.Perm (Fin (Nat.card G)) →* Matrix.GeneralLinearGroup (Fin (Nat.card G)) ℤ :=
    MonoidHom.toHomUnits (Matrix.permMatrixHom (R := ℤ))
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_one g).2 fun σ h => ?_
    have h1 : (σ⁻¹).permMatrix ℤ = 1 := congrArg Units.val h
    have h2 : ∀ i, σ⁻¹ i = i := fun i => by
      have := congrFun (congrFun h1 i) i
      by_contra hne
      refine hne (?_ : σ.symm i = i)
      simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] using this
    exact inv_eq_one.1 (Equiv.ext h2)
  have e1 := MonoidHom.ofInjective hf
  have e2 := MonoidHom.ofInjective (f := g.comp f) (hg.comp hf)
  exact ⟨_, _, _, ⟨e1⟩, ⟨e2⟩, ⟨e1.symm.trans e2⟩⟩

/-- Among the bijections between two finite groups with `n` elements at most one in `n` is a
homomorphism. -/
theorem few_homs (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] :
    Nat.card H * Nat.card {e : G ≃ H // ∀ x y, e (x * y) = e x * e y} ≤ Nat.card (G ≃ H) := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun p : H × {e : G ≃ H // ∀ x y, e (x * y) = e x * e y} => p.2.1.trans (Equiv.mulLeft p.1)) ?_
  rintro ⟨h, e, he⟩ ⟨h', e', he'⟩ eq
  have pt (x : G) : h * e x = h' * e' x := congrArg (fun t : G ≃ H => t x) eq
  have o : e 1 = 1 := by simpa using he 1 1
  have o' : e' 1 = 1 := by simpa using he' 1 1
  have hh : h = h' := by simpa [o, o'] using pt 1
  subst hh
  have : e = e' := Equiv.ext fun x => mul_left_cancel (pt x)
  subst this
  rfl

/-- `…/prove-that-they-differ`. For all finite groups `G` and `H`, five elements of order `2` in `G`
and three in `H` exclude an isomorphism, and so does the fact that every element of `H`, but not
every element of `G`, is a square. The three other facts do not exclude one: there are isomorphic
groups whose centres have two elements each; isomorphic groups that consist of permutations and of
matrices; and isomorphic groups with a bijection that is not a homomorphism.
The explanation: an isomorphism keeps orders and carries squares to squares; centres of the same size
also occur for groups that are not isomorphic (`D₄` and `Q₈`); every finite group can be written with
permutations and with matrices; and if two isomorphic finite groups have at least three elements, fewer
than half of the bijections between them are homomorphisms. -/
theorem prove_that_they_differ :
    ((∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H],
        count G 2 = 5 → count H 2 = 3 → IsEmpty (G ≃* H)) ∧
      (¬ ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
        Nat.card (Subgroup.center G) = 2 → Nat.card (Subgroup.center H) = 2 → IsEmpty (G ≃* H)) ∧
      (¬ ∀ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
        (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)), IsEmpty (G ≃* H)) ∧
      (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H],
        (∀ h : H, ∃ x, h = x ^ 2) → (¬ ∀ g : G, ∃ x, g = x ^ 2) → IsEmpty (G ≃* H)) ∧
      (¬ ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
        (∃ e : G ≃ H, ¬ ∀ x y, e (x * y) = e x * e y) → IsEmpty (G ≃* H))) ∧
    (∀ (G H : Type*) [Group G] [Group H] (e : G ≃* H),
      (∀ g, orderOf (e g) = orderOf g) ∧ e '' squares G = squares H) ∧
    (Nat.card (Subgroup.center (DihedralGroup 4)) = 2 ∧
      Nat.card (Subgroup.center (QuaternionGroup 2)) = 2 ∧
      IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2)) ∧
    (∀ (G : Type*) [Group G] [Finite G], ∃ (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)))
      (M : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)),
      Nonempty (G ≃* P) ∧ Nonempty (G ≃* M) ∧ Nonempty (P ≃* M)) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H], Nonempty (G ≃* H) →
      3 ≤ Nat.card G →
      2 * Nat.card {e : G ≃ H // ∀ x y, e (x * y) = e x * e y} < Nat.card (G ≃ H)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨centres.1, centres.2, ⟨fun e => ?_⟩⟩,
    fun G _ _ => two_ways G, ?_⟩
  · intro G H _ _ _ _ h5 h3
    exact ⟨fun e => by have := count_congr e 2; omega⟩
  · intro h
    exact (h _ _ centres.1 centres.1).false (MulEquiv.refl _)
  · intro h
    obtain ⟨n, P, M, -, -, ⟨e⟩⟩ := two_ways (C 2)
    exact (h n P M).false e
  · intro G H _ _ _ _ hH hG
    refine ⟨fun e => hG fun g => ?_⟩
    obtain ⟨x, hx⟩ := hH (e g)
    exact ⟨e.symm x, by rw [← map_pow, ← hx, e.symm_apply_apply]⟩
  · intro h
    exact (h (C 2) (C 2) ⟨Equiv.swap 1 (Multiplicative.ofAdd 1), by decide⟩).false
      (MulEquiv.refl _)
  · intro G H _ _ e
    refine ⟨fun g => MulEquiv.orderOf_eq e g, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, map_pow e x 2⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨e.symm x ^ 2, ⟨_, rfl⟩, by rw [map_pow, e.apply_symm_apply]⟩
  · have := count_congr e 2
    rw [involutions_eight.1, involutions_eight.2] at this
    omega
  · rintro G H _ _ _ _ ⟨e⟩ h3
    have h := few_homs G H
    rw [← Nat.card_congr e.toEquiv] at h
    have pos : 0 < Nat.card {e : G ≃ H // ∀ x y, e (x * y) = e x * e y} :=
      Nat.card_pos_iff.2 ⟨⟨⟨e.toEquiv, map_mul e⟩⟩, inferInstance⟩
    nlinarith

/-! ### Make a row -/

/-- The row of `S₃ × C₃` for the permutations of `0, 1, 2` and the residues modulo `3`. -/
theorem row_model : count (Equiv.Perm (Fin 3) × C 3) 1 = 1 ∧
    count (Equiv.Perm (Fin 3) × C 3) 2 = 3 ∧ count (Equiv.Perm (Fin 3) × C 3) 3 = 8 ∧
    count (Equiv.Perm (Fin 3) × C 3) 6 = 6 ∧ count (Equiv.Perm (Fin 3) × C 3) 9 = 0 := by
  rw [count_eq (by norm_num), count_eq (by norm_num), count_eq (by norm_num),
    count_eq (by norm_num), count_eq (by norm_num)]
  decide +kernel

/-- `…/row-of-a-product`. The product of the group of the permutations of any three things with any
cyclic group with three elements has `18` elements: one of order `1`, three of order `2`, eight of
order `3`, six of order `6` and none of order `9`.
The explanation: `S₃` has `1`, `3`, `2` elements of the orders `1`, `2`, `3`, and `C₃` has `1` and `2`
of the orders `1` and `3`. The order of a pair is the least common multiple. A pair has order `2`
exactly if it is `(x, e)` with `x` of order `2`; its order divides `3` exactly if both orders do, which
holds for `9` pairs; it is `6` exactly for `x` of order `2` and `y` of order `3`. -/
theorem row_of_a_product :
    (∀ (X K : Type*) [Group K] [IsCyclic K], Nat.card X = 3 → Nat.card K = 3 →
      (count (Equiv.Perm X × K) 2 = 3 ∧ count (Equiv.Perm X × K) 3 = 8 ∧
        count (Equiv.Perm X × K) 6 = 6 ∧ count (Equiv.Perm X × K) 9 = 0) ∧
      count (Equiv.Perm X × K) 1 = 1 ∧ Nat.card (Equiv.Perm X × K) = 1 + 3 + 8 + 6) ∧
    (count (Equiv.Perm (Fin 3)) 1 = 1 ∧ count (Equiv.Perm (Fin 3)) 2 = 3 ∧
      count (Equiv.Perm (Fin 3)) 3 = 2 ∧ count (C 3) 1 = 1 ∧ count (C 3) 3 = 2) ∧
    (∀ (A B : Type*) [Group A] [Group B] (x : A) (y : B),
      orderOf (x, y) = (orderOf x).lcm (orderOf y) ∧
      (orderOf (x, y) ∣ 3 ↔ orderOf x ∣ 3 ∧ orderOf y ∣ 3)) ∧
    (∀ (x : Equiv.Perm (Fin 3)) (y : C 3),
      (orderOf (x, y) = 2 ↔ orderOf x = 2 ∧ y = 1) ∧
      (orderOf (x, y) = 6 ↔ orderOf x = 2 ∧ orderOf y = 3)) ∧
    Nat.card {p : Equiv.Perm (Fin 3) × C 3 // orderOf p ∣ 3} = 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X K _ _ hX hK
    have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    have e : Equiv.Perm X × K ≃* Equiv.Perm (Fin 3) × C 3 :=
      MulEquiv.prodCongr (Finite.equivFinOfCardEq hX).permCongrHom
        (mulEquivOfCyclicCardEq (by simp [hK]))
    obtain ⟨h1, h2, h3, h6, h9⟩ := row_model
    refine ⟨⟨(count_congr e _).trans h2, (count_congr e _).trans h3, (count_congr e _).trans h6,
      (count_congr e _).trans h9⟩, (count_congr e _).trans h1, ?_⟩
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    decide +kernel
  · rw [count_eq (by norm_num), count_eq (by norm_num), count_eq (by norm_num),
      count_eq (by norm_num), count_eq (by norm_num)]
    decide +kernel
  · intro A B _ _ x y
    rw [Prod.orderOf]
    exact ⟨rfl, Nat.lcm_dvd_iff⟩
  · simp only [order_iff (show 0 < 2 by norm_num), order_iff (show 0 < 3 by norm_num),
      order_iff (show 0 < 6 by norm_num)]
    have k2 : ∀ (x : Equiv.Perm (Fin 3)) (y : C 3),
        ((x, y) ^ 2 = 1 ∧ ∀ m ∈ Finset.range 2, 0 < m → (x, y) ^ m ≠ 1) ↔
          (x ^ 2 = 1 ∧ ∀ m ∈ Finset.range 2, 0 < m → x ^ m ≠ 1) ∧ y = 1 := by decide +kernel
    have k6 : ∀ (x : Equiv.Perm (Fin 3)) (y : C 3),
        ((x, y) ^ 6 = 1 ∧ ∀ m ∈ Finset.range 6, 0 < m → (x, y) ^ m ≠ 1) ↔
          (x ^ 2 = 1 ∧ ∀ m ∈ Finset.range 2, 0 < m → x ^ m ≠ 1) ∧
          y ^ 3 = 1 ∧ ∀ m ∈ Finset.range 3, 0 < m → y ^ m ≠ 1 := by decide +kernel
    exact fun x y => ⟨k2 x y, k6 x y⟩
  · simp only [orderOf_dvd_iff_pow_eq_one]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel

/-! ### Is one number enough? -/

/-- A group with `2p` elements, for an odd prime `p`, is put together from the cyclic group with `p`
elements and an element of order `2` that commutes with it or inverts it. -/
theorem split_two_p {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hG : Nat.card G = 2 * p) :
    (∃ (f : C p →* G) (s : G), Split (fun x : C p => x) 2 f s) ∨
    (∃ (f : C p →* G) (s : G), Split (fun x : C p => x⁻¹) 2 f s) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have fin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; simp [hp.ne_zero])
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p (hG ▸ dvd_mul_left p 2)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' 2 (hG ▸ dvd_mul_right 2 p)
  have ix : (Subgroup.zpowers a).index = 2 := by
    have := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, hG, mul_comm 2] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have nor := Subgroup.normal_of_index_eq_two ix
  have hm := nor.conj_mem a (Subgroup.mem_zpowers a) b
  rw [← mem_powers_iff_mem_zpowers] at hm
  obtain ⟨t, ht⟩ := hm
  have ht : b * a * b⁻¹ = a ^ t := ht.symm
  have hb2 : b ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq hb)
  have ht2 := TwentyAndTwentyEight.twist_pow (n := 2) ha ht (by rw [hb2, one_mul, mul_one])
  have hi := powers_inj ha
  have hd := TwentyAndTwentyEight.disj_of_coprime hi (s := b) (by
    rw [hb, TwoRunsPSquaredQ.card_C]
    exact (Nat.coprime_primes hp Nat.prime_two).2 h2)
  have hs := TwentyAndTwentyEight.surj_of_card hi hb hd (by
    rw [hG, TwoRunsPSquaredQ.card_C, mul_comm])
  have ap : a ^ p = 1 := ha ▸ pow_orderOf_eq_one a
  rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans ht2) with h | h
  · refine .inl ⟨_, b, ⟨fun x => ?_, hi, hb, hd, hs⟩⟩
    have e : a ^ t = a ^ 1 := pow_eq_pow_iff_modEq.2 (ha.symm ▸
      (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [h, Nat.cast_one]))
    rw [powers_apply, ← conj_pow, ht, e, pow_one]
  · refine .inr ⟨_, b, ⟨fun x => ?_, hi, hb, hd, hs⟩⟩
    have e : a ^ t = a⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ, ← orderOf_dvd_iff_pow_eq_one, ha,
        ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [h]; ring
    rw [map_inv, powers_apply, ← conj_pow, ht, e, inv_pow]

/-- For an odd prime `p`, two groups with `2p` elements are isomorphic if they have equally many elements of
order `2`. -/
theorem iso_two_p {G H : Type*} [Group G] [Group H] {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hG : Nat.card G = 2 * p) (hH : Nat.card H = 2 * p) (h : count G 2 = count H 2) :
    Nonempty (G ≃* H) := by
  have odd : Odd (Nat.card (C p)) := by
    rw [TwoRunsPSquaredQ.card_C]; exact hp.odd_of_ne_two h2
  have one : Nat.card {a : C p // a = a⁻¹} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, ⟨1, by simp⟩⟩
    have (z : {a : C p // a = a⁻¹}) : z.1 = 1 := by
      have h1 : z.1 ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [z.2]; simp
      have h3 := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.2 h1) (orderOf_dvd_natCard z.1)
      rw [Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.2 odd)] at h3
      exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)
    exact Subtype.ext ((this x).trans (this y).symm)
  have all : Nat.card {a : C p // a⁻¹ = a⁻¹} = p := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl), TwoRunsPSquaredQ.card_C]
  have ne := hp.one_lt.ne'
  rcases split_two_p hp h2 hG with ⟨f, s, a⟩ | ⟨f, s, a⟩ <;>
    rcases split_two_p hp h2 hH with ⟨g, t, b⟩ | ⟨g, t, b⟩
  · exact a.iso b
  · rw [a.count_two odd, b.count_two odd, one, all] at h; exact absurd h.symm ne
  · rw [a.count_two odd, b.count_two odd, one, all] at h; exact absurd h ne
  · exact a.iso b

/-- The numbers of elements of order `2` in the groups of the drill. -/
theorem involutions : (count (C 4) 2 = 1 ∧ count (C 2 × C 2) 2 = 3) ∧
    (count (C 6) 2 = 1 ∧ count (DihedralGroup 3) 2 = 3) ∧
    (count (C 10) 2 = 1 ∧ count (DihedralGroup 5) 2 = 5) ∧
    (count (C 9) 2 = 0 ∧ count (C 3 × C 3) 2 = 0) ∧
    (count (C 12) 2 = 1 ∧ count (QuaternionGroup 3) 2 = 1) := by
  simp only [count_eq two_pos]
  decide +kernel

/-- Two groups with four elements are isomorphic if they have equally many elements of order `2`. -/
theorem iso_four {G H : Type*} [Group G] [Group H] (hG : Nat.card G = 4) (hH : Nat.card H = 4)
    (h : count G 2 = count H 2) : Nonempty (G ≃* H) := by
  obtain ⟨⟨c, v⟩, -⟩ := involutions
  rcases order_sq Nat.prime_two hG with ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩ <;>
    rcases order_sq Nat.prime_two hH with ⟨⟨b⟩⟩ | ⟨⟨b⟩⟩
  · exact ⟨a.trans b.symm⟩
  · have e1 := (count_congr a 2).trans c
    have e2 := (count_congr b 2).trans v
    omega
  · have e1 := (count_congr a 2).trans v
    have e2 := (count_congr b 2).trans c
    omega
  · exact ⟨a.trans b.symm⟩

/-- `C₉` and `C₃ × C₃` are not isomorphic. -/
theorem nine : IsEmpty (C 9 ≃* C 3 × C 3) := by
  refine ⟨fun e => ?_⟩
  have h : ∀ x : C 3 × C 3, x ^ 3 = 1 := by decide
  have := h (e (Multiplicative.ofAdd (1 : ZMod 9)))
  rw [← map_pow, e.map_eq_one_iff] at this
  exact absurd this (by decide)

/-- A group that is generated by `a` of order `6` and `b` with `b² = a³` and `bab⁻¹ = a⁻¹` is the
dicyclic group with `12` elements. -/
theorem dicyclic {G : Type*} [Group G] {a b : G} (ha : orderOf a = 6) (hb : b ^ 2 = a ^ 3)
    (h : b * a * b⁻¹ = a⁻¹) (hg : Subgroup.closure {a, b} = ⊤) :
    Nonempty (G ≃* QuaternionGroup 3) := by
  have a6 : a ^ 6 = 1 := ha ▸ pow_orderOf_eq_one a
  have ha' : orderOf (a ^ 2) = 3 := by
    rw [orderOf_pow_of_dvd two_ne_zero (by rw [ha]; norm_num), ha]
  have hb' : orderOf b = 4 := by
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · rw [pow_one, hb, ← orderOf_dvd_iff_pow_eq_one, ha]; norm_num
    · rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hb, ← pow_mul, a6]
  have hi := powers_inj ha'
  have hc (x : C 3) : b * powers (a ^ 2) (ha' ▸ pow_orderOf_eq_one (a ^ 2)) x * b⁻¹ =
      powers (a ^ 2) (ha' ▸ pow_orderOf_eq_one (a ^ 2)) x⁻¹ := by
    rw [map_inv, powers_apply, ← conj_pow, ← conj_pow, h, inv_pow, inv_pow]
  have hd := TwentyAndTwentyEight.disj_of_coprime hi (s := b) (by
    rw [hb', TwoRunsPSquaredQ.card_C]; norm_num)
  obtain ⟨f, hf⟩ := TwentyAndTwentyEight.split_dicyclic 3 (by norm_num)
  refine Split.iso (s := b)
    ⟨hc, hi, hb', hd, TwentyAndTwentyEight.surj_of_closure (by omega) hc ?_⟩ hf
  rw [eq_top_iff, ← hg, Subgroup.closure_le]
  obtain ⟨y, hy⟩ := TwentyAndTwentyEight.mem_powers (ha' ▸ pow_orderOf_eq_one (a ^ 2)) 2
  have mb := Subgroup.subset_closure (k := Set.range
    (powers (a ^ 2) (ha' ▸ pow_orderOf_eq_one (a ^ 2))) ∪ {b}) (Or.inr rfl)
  have e : b ^ 2 * (a ^ 2) ^ 2 = a := by
    rw [hb, ← pow_mul, ← pow_add, show 3 + 2 * 2 = 6 + 1 from rfl, pow_succ, a6, one_mul]
  have ma := mul_mem (pow_mem mb 2) (Subgroup.subset_closure (Or.inl ⟨y, hy⟩))
  rw [e] at ma
  rintro x (rfl | rfl)
  exacts [ma, mb]

/-- The dicyclic group with `12` elements has generators as in the drill. -/
theorem dicyclic_generators : ∃ a b : QuaternionGroup 3, orderOf a = 6 ∧ b ^ 2 = a ^ 3 ∧
    b * a * b⁻¹ = a⁻¹ ∧ Subgroup.closure {a, b} = ⊤ := by
  refine ⟨.a 1, .xa 0, QuaternionGroup.orderOf_a_one, by decide, by decide, ?_⟩
  rw [eq_top_iff]
  intro x _
  have ma : (QuaternionGroup.a 1 : QuaternionGroup 3) ∈ Subgroup.closure
    {QuaternionGroup.a 1, QuaternionGroup.xa 0} := Subgroup.subset_closure (.inl rfl)
  have mb : (QuaternionGroup.xa 0 : QuaternionGroup 3) ∈ Subgroup.closure
    {QuaternionGroup.a 1, QuaternionGroup.xa 0} := Subgroup.subset_closure (.inr rfl)
  have key : ∀ x : QuaternionGroup 3,
      ∃ i : Fin 6, x = .a 1 ^ (i : ℕ) ∨ x = .xa 0 * .a 1 ^ (i : ℕ) := by decide +kernel
  obtain ⟨i, rfl | rfl⟩ := key x
  · exact pow_mem ma _
  · exact mul_mem mb (pow_mem ma _)

/-- The dicyclic group with `12` elements is not cyclic. -/
theorem twelve : IsEmpty (C 12 ≃* QuaternionGroup 3) := by
  refine ⟨fun e => ?_⟩
  exact TwentyAndTwentyEight.dicyclic_not_comm (n := 3) (by norm_num)
    ((TwentyAndTwentyEight.comm_congr e).1 fun x y => mul_comm x y)

/-- For an odd prime `p`, every group with `2p` elements is cyclic or the group of the symmetries of a regular polygon with
`p` corners, as soon as these two have `1` and `p` elements of order `2`. -/
theorem list_two_p {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hG : Nat.card G = 2 * p) (hc : count (C (2 * p)) 2 = 1) (hd : count (DihedralGroup p) 2 = p) :
    Nonempty (G ≃* C (2 * p)) ∨ Nonempty (G ≃* DihedralGroup p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h : count G 2 = count (C (2 * p)) 2
  · exact .inl (iso_two_p hp h2 hG (TwoRunsPSquaredQ.card_C _) h)
  · right
    refine iso_two_p hp h2 hG DihedralGroup.nat_card ?_
    have odd : Odd (Nat.card (C p)) := by
      rw [TwoRunsPSquaredQ.card_C]; exact hp.odd_of_ne_two h2
    rcases split_two_p hp h2 hG with ⟨f, s, a⟩ | ⟨f, s, a⟩
    · refine absurd ?_ h
      rcases split_two_p hp h2 (TwoRunsPSquaredQ.card_C (2 * p)) with ⟨g, t, b⟩ | ⟨g, t, b⟩
      · rw [a.count_two odd, b.count_two odd]
      · have := b.count_two odd
        rw [hc, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl),
          TwoRunsPSquaredQ.card_C] at this
        exact absurd this.symm hp.one_lt.ne'
    · rw [a.count_two odd, hd, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl),
        TwoRunsPSquaredQ.card_C]

/-- `…/only-the-involutions`. For `n = 4`, `6` and `10` any two groups with `n` elements and equally
many elements of order `2` are isomorphic. For `n = 9` and `n = 12` this is false.
The explanation: every group with `4`, `6` or `10` elements is one of two, whose numbers are `1` and
`3`, `1` and `3`, `1` and `5`. A group with `9` elements has no element of order `2`, and there are
exactly two such groups. The cyclic group with `12` elements has one element of order `2`. So has
every group generated by `a` of order `6` and `b` with `b² = a³` and `bab⁻¹ = a⁻¹`; it has `12`
elements and is not cyclic, and it exists. -/
theorem only_the_involutions :
    ((∀ (G H : Type*) [Group G] [Group H], Nat.card G = 4 → Nat.card H = 4 →
        count G 2 = count H 2 → Nonempty (G ≃* H)) ∧
      (∀ (G H : Type*) [Group G] [Group H], Nat.card G = 6 → Nat.card H = 6 →
        count G 2 = count H 2 → Nonempty (G ≃* H)) ∧
      (¬ ∀ (G H : Type) [Group G] [Group H], Nat.card G = 9 → Nat.card H = 9 →
        count G 2 = count H 2 → Nonempty (G ≃* H)) ∧
      (∀ (G H : Type*) [Group G] [Group H], Nat.card G = 10 → Nat.card H = 10 →
        count G 2 = count H 2 → Nonempty (G ≃* H)) ∧
      (¬ ∀ (G H : Type) [Group G] [Group H], Nat.card G = 12 → Nat.card H = 12 →
        count G 2 = count H 2 → Nonempty (G ≃* H))) ∧
    ((∀ (G : Type*) [Group G], Nat.card G = 4 → Nonempty (G ≃* C 4) ∨ Nonempty (G ≃* C 2 × C 2)) ∧
      (∀ (G : Type*) [Group G], Nat.card G = 6 →
        Nonempty (G ≃* C 6) ∨ Nonempty (G ≃* DihedralGroup 3)) ∧
      (∀ (G : Type*) [Group G], Nat.card G = 10 →
        Nonempty (G ≃* C 10) ∨ Nonempty (G ≃* DihedralGroup 5)) ∧
      count (C 4) 2 = 1 ∧ count (C 2 × C 2) 2 = 3 ∧ count (C 6) 2 = 1 ∧
      count (DihedralGroup 3) 2 = 3 ∧ count (C 10) 2 = 1 ∧ count (DihedralGroup 5) 2 = 5) ∧
    ((∀ (G : Type*) [Group G], Nat.card G = 9 → count G 2 = 0 ∧
        (Nonempty (G ≃* C 9) ∨ Nonempty (G ≃* C 3 × C 3))) ∧ IsEmpty (C 9 ≃* C 3 × C 3)) ∧
    (count (C 12) 2 = 1 ∧
      (∀ (G : Type*) [Group G] (a b : G), orderOf a = 6 → b ^ 2 = a ^ 3 → b * a * b⁻¹ = a⁻¹ →
        Subgroup.closure {a, b} = ⊤ → Nat.card G = 12 ∧ count G 2 = 1 ∧ ¬ IsCyclic G) ∧
      ∃ (G : Type) (_ : Group G) (a b : G), orderOf a = 6 ∧ b ^ 2 = a ^ 3 ∧ b * a * b⁻¹ = a⁻¹ ∧
        Subgroup.closure {a, b} = ⊤) := by
  obtain ⟨⟨c4, v4⟩, ⟨c6, d3⟩, ⟨c10, d5⟩, ⟨c9, v9⟩, c12, q12⟩ := involutions
  have card9 : Nat.card (C 3 × C 3) = 9 := by simp
  have card12 : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  refine ⟨⟨fun G H _ _ => iso_four, fun G H _ _ hG hH => ?_, fun h => ?_, fun G H _ _ hG hH => ?_,
    fun h => ?_⟩, ⟨fun G _ hG => order_sq Nat.prime_two hG, fun G _ hG => ?_, fun G _ hG => ?_,
    c4, v4, c6, d3, c10, d5⟩, ⟨fun G _ hG => ?_, nine⟩, c12, fun G _ a b ha hb h hg => ?_, ?_⟩
  · exact iso_two_p Nat.prime_three (by norm_num) hG hH
  · obtain ⟨e⟩ := h (C 9) (C 3 × C 3) (TwoRunsPSquaredQ.card_C 9) card9 (c9.trans v9.symm)
    exact nine.false e
  · exact iso_two_p Nat.prime_five (by norm_num) hG hH
  · obtain ⟨e⟩ := h (C 12) (QuaternionGroup 3) (TwoRunsPSquaredQ.card_C 12) card12
      (c12.trans q12.symm)
    exact twelve.false e
  · exact list_two_p Nat.prime_three (by norm_num) hG c6 d3
  · exact list_two_p Nat.prime_five (by norm_num) hG c10 d5
  · have l := order_sq Nat.prime_three hG
    refine ⟨?_, l⟩
    rcases l with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact (count_congr e 2).trans c9
    · exact (count_congr e 2).trans v9
  · obtain ⟨e⟩ := dicyclic ha hb h hg
    have cG := (Nat.card_congr e.toEquiv).trans card12
    refine ⟨cG, (count_congr e 2).trans q12, fun cyc => ?_⟩
    exact twelve.false ((mulEquivOfCyclicCardEq
      ((TwoRunsPSquaredQ.card_C 12).trans cG.symm)).trans e)
  · exact ⟨_, _, dicyclic_generators⟩

/-! ### Other things to count -/

/-- The squares of a cyclic group with `8` elements and the generator `a`. -/
theorem squares_cyclic (G : Type*) [Group G] (a : G) (hG : Nat.card G = 8)
    (ha : ∀ x, x ∈ Subgroup.zpowers a) : squares G = {1, a ^ 2, a ^ 4, a ^ 6} := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have o : orderOf a = 8 := (orderOf_eq_card_of_forall_mem_zpowers ha).trans hG
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (ha x)
    change (a ^ n) ^ 2 ∈ _
    rw [← pow_mul, ← pow_mod_orderOf a (n * 2), o]
    have : n * 2 % 8 = 0 ∨ n * 2 % 8 = 2 ∨ n * 2 % 8 = 4 ∨ n * 2 % 8 = 6 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> simp
  · rintro x (rfl | rfl | rfl | rfl)
    exacts [⟨1, by simp⟩, ⟨a, rfl⟩, ⟨a ^ 2, by rw [← pow_mul]⟩, ⟨a ^ 3, by rw [← pow_mul]⟩]

/-- `…/count-the-squares`. The numbers of squares are `4`, `2`, `2`, `1`, for every cyclic group with
`8` elements, the symmetries of a square, `Q₈` and `C₂ × C₂ × C₂`.
The explanation: in a cyclic group with `8` elements and the generator `a` the squares are `e`, `a²`,
`a⁴`, `a⁶`. The square of a reflection is `e`, the squares of turns are `e` and the half turn, and
both occur. The squares in `Q₈`, that is, in the quaternions `±1, ±i, ±j, ±k`, are `1` and `-1`. In
`C₂ × C₂ × C₂` all squares are `e`. The symmetries of a square and `Q₈` have different numbers of
elements of order `2`. -/
theorem count_the_squares :
    ((∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 8 → Nat.card (squares G) = 4) ∧
      Nat.card (squares (DihedralGroup 4)) = 2 ∧ Nat.card (squares (QuaternionGroup 2)) = 2 ∧
      Nat.card (squares (C 2 × C 2 × C 2)) = 1) ∧
    (∀ (G : Type*) [Group G] (a : G), Nat.card G = 8 → (∀ x, x ∈ Subgroup.zpowers a) →
      squares G = {1, a ^ 2, a ^ 4, a ^ 6}) ∧
    ((∀ i : ZMod 4, (DihedralGroup.sr i) ^ 2 = 1) ∧
      {s : DihedralGroup 4 | ∃ i, s = (.r i) ^ 2} = {1, .r 2} ∧
      squares (DihedralGroup 4) = {1, .r 2}) ∧
    (q8 '' squares (QuaternionGroup 2) = {1, -1} ∧ Function.Injective q8 ∧
      Set.range q8 = {1, -1, qi, -qi, qj, -qj, qk, -qk}) ∧
    (∀ x : C 2 × C 2 × C 2, x ^ 2 = 1) ∧
    count (DihedralGroup 4) 2 ≠ count (QuaternionGroup 2) 2 := by
  have d4 : squares (DihedralGroup 4) = {1, .r 2} := by
    ext s
    change (∃ x, s = x ^ 2) ↔ s = 1 ∨ s = .r 2
    revert s; decide +kernel
  have q : squares (QuaternionGroup 2) = {1, .a 2} := by
    ext s
    change (∃ x, s = x ^ 2) ↔ s = 1 ∨ s = .a 2
    revert s; decide +kernel
  have v : ∀ x : C 2 × C 2 × C 2, x ^ 2 = 1 := by decide
  have v' : squares (C 2 × C 2 × C 2) = {1} := by
    ext s
    exact ⟨fun ⟨x, hx⟩ => hx.trans (v x), fun h => ⟨1, h.trans (one_pow 2).symm⟩⟩
  refine ⟨⟨fun G _ _ hG => ?_, ?_, ?_, ?_⟩, fun G _ => squares_cyclic G, ⟨by decide, ?_, d4⟩,
    ⟨?_, q8_model.1, q8_model.2.1⟩, v, ?_⟩
  · obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have o : orderOf a = 8 := (orderOf_eq_card_of_forall_mem_zpowers ha).trans hG
    have im : squares G = (fun i => a ^ i) '' (({0, 2, 4, 6} : Finset ℕ) : Set ℕ) := by
      rw [squares_cyclic G a hG ha]; simp [Set.image_insert_eq]
    rw [im, Nat.card_coe_set_eq, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    · rfl
    · intro i hi j hj e
      have h := pow_eq_pow_iff_modEq.1 e
      rw [o] at h
      have b : ∀ i ∈ ({0, 2, 4, 6} : Finset ℕ), i < 8 := by decide
      exact Nat.ModEq.eq_of_lt_of_lt h (b i hi) (b j hj)
  · rw [d4, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  · rw [q, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  · rw [v', Nat.card_coe_set_eq, Set.ncard_singleton]
  · ext s
    change (∃ i, s = DihedralGroup.r i ^ 2) ↔ s = 1 ∨ s = .r 2
    revert s; decide +kernel
  · rw [q, Set.image_pair, map_one, q8_model.2.2.1]
  · rw [involutions_eight.1, involutions_eight.2]; norm_num

/-- If `A` is commutative, only the second entries of `A × B` matter for commuting. -/
theorem commuting_prod (A B : Type*) [Group A] [Group B] (hA : ∀ x y : A, x * y = y * x) :
    (∀ p q : A × B, p * q = q * p ↔ p.2 * q.2 = q.2 * p.2) ∧
    commuting (A × B) = Nat.card A * Nat.card A * commuting B := by
  have h (p q : A × B) : p * q = q * p ↔ p.2 * q.2 = q.2 * p.2 :=
    ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext (hA _ _) e⟩
  refine ⟨h, ?_⟩
  rw [commuting, commuting, ← Nat.card_prod, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => ((p.1.1.1, p.1.2.1), ⟨(p.1.1.2, p.1.2.2), (h _ _).1 p.2⟩)
      invFun := fun p => ⟨((p.1.1, p.2.1.1), (p.1.2, p.2.1.2)), (h _ _).2 p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `…/commuting-pairs`. The numbers of commuting pairs are `40` in `Q₈`, `40` in the symmetries of a
square and `160` in `C₂ × Q₈`.
The explanation: in `Q₈` all `8` elements commute with `x = ±1`, and with each other `x` commute
exactly its powers, which are `4`. In the symmetries of a square all commute with `e` and the half
turn, and exactly `4` with each other element. In `A × B` with `A` commutative only the second entries
matter, and the number is `|A| · |A|` times the number for `B` (for finite groups; otherwise both sides are `0`). In a commutative group with `16`
elements it is `256`. -/
theorem commuting_pairs :
    (commuting (QuaternionGroup 2) = 40 ∧ commuting (DihedralGroup 4) = 40 ∧
      commuting (C 2 × QuaternionGroup 2) = 160) ∧
    ((∀ x : QuaternionGroup 2, q8 x = 1 ∨ q8 x = -1 → ∀ y, x * y = y * x) ∧
      (∀ x : QuaternionGroup 2, ¬ (q8 x = 1 ∨ q8 x = -1) →
        {y | x * y = y * x} = (Subgroup.zpowers x : Set (QuaternionGroup 2)) ∧
        Nat.card {y // x * y = y * x} = 4) ∧
      Nat.card {x : QuaternionGroup 2 // ¬ (q8 x = 1 ∨ q8 x = -1)} = 6 ∧
      Nat.card (QuaternionGroup 2) = 8) ∧
    ((∀ x : DihedralGroup 4, x = 1 ∨ x = .r 2 → ∀ y, x * y = y * x) ∧
      (∀ x : DihedralGroup 4, ¬ (x = 1 ∨ x = .r 2) → Nat.card {y // x * y = y * x} = 4)) ∧
    (∀ (A B : Type*) [Group A] [Group B], (∀ x y : A, x * y = y * x) →
      (∀ p q : A × B, p * q = q * p ↔ p.2 * q.2 = q.2 * p.2) ∧
      commuting (A × B) = Nat.card A * Nat.card A * commuting B) ∧
    (∀ (G : Type*) [Group G], (∀ x y : G, x * y = y * x) → Nat.card G = 16 →
      commuting G = 256) := by
  have q : commuting (QuaternionGroup 2) = 40 := by
    rw [commuting, Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  have d : commuting (DihedralGroup 4) = 40 := by
    rw [commuting, Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  refine ⟨⟨q, d, ?_⟩, ⟨by decide +kernel, fun x hx => ⟨?_, ?_⟩, ?_, ?_⟩, ⟨by decide +kernel, ?_⟩,
    fun A B _ _ hA => commuting_prod A B hA, fun G _ hG h => ?_⟩
  · rw [(commuting_prod _ _ fun x y => mul_comm x y).2, q, TwoRunsPSquaredQ.card_C]
  · refine Set.Subset.antisymm (fun y hy => ?_) ?_
    · have key : ∀ x : QuaternionGroup 2, ¬ (q8 x = 1 ∨ q8 x = -1) → ∀ y, x * y = y * x →
          ∃ i : Fin 4, x ^ (i : ℕ) = y := by decide +kernel
      obtain ⟨i, hi⟩ := key x hx y hy
      exact hi ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _
    · rintro _ ⟨n, rfl⟩
      exact (Commute.refl x).zpow_right n
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert x; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · intro x hx
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert x; decide +kernel
  · have e : {p : G × G // p.1 * p.2 = p.2 * p.1} ≃ G × G :=
      Equiv.subtypeUnivEquiv fun p => hG p.1 p.2
    rw [commuting, Nat.card_congr e, Nat.card_prod, h]

/-- The triples of residues modulo `3` with the product
`(x, y, z)(x', y', z') = (x + x', y + y', z + z' + xy')`. -/
@[ext] structure Triples where
  /-- The first entry. -/
  x : ZMod 3
  /-- The second entry. -/
  y : ZMod 3
  /-- The third entry. -/
  z : ZMod 3
  deriving DecidableEq

namespace Triples

/-- The product of the drill. -/
instance : Mul Triples := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩
instance : One Triples := ⟨⟨0, 0, 0⟩⟩
instance : Inv Triples := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩

theorem mul_def (a b : Triples) :
    a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩ := rfl
theorem one_def : (1 : Triples) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (a : Triples) : a⁻¹ = ⟨-a.x, -a.y, -a.z + a.x * a.y⟩ := rfl

instance : Group Triples :=
  Group.ofLeftAxioms
    (fun a b c => by ext <;> simp only [mul_def] <;> ring)
    (fun a => by ext <;> simp only [mul_def, one_def] <;> ring)
    (fun a => by ext <;> simp only [mul_def, one_def, inv_def] <;> ring)

/-- As a set these are all triples. -/
def equiv : Triples ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun a := (a.x, a.y, a.z)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card : Nat.card Triples = 27 := by
  rw [Nat.card_congr equiv]; simp

/-- The calculation of the drill, with the third power written out. -/
theorem cube (x y z : ZMod 3) : (⟨x, y, z⟩ : Triples) ^ 3 = ⟨3 * x, 3 * y, 3 * z + 3 * x * y⟩ := by
  rw [pow_succ, pow_two, mul_def, mul_def]
  ext <;> ring

end Triples

/-- `x³ = e` for all `x` says that every element other than `e` has order `3`. -/
theorem order_three {G : Type*} [Group G] (h : ∀ x : G, x ^ 3 = 1) (x : G) (hx : x ≠ 1) :
    orderOf x = 3 :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  orderOf_eq_prime (h x) hx

/-- If every element other than `e` has order `2`, the group is commutative. -/
theorem comm_of_two {G : Type*} [Group G] (h : ∀ x : G, x ≠ 1 → orderOf x = 2) (x y : G) :
    x * y = y * x := by
  have s (z : G) : z * z = 1 := by
    by_cases hz : z = 1
    · simp [hz]
    · rw [← pow_two, ← h z hz, pow_orderOf_eq_one]
  have i (z : G) : z⁻¹ = z := inv_eq_of_mul_eq_one_left (s z)
  calc x * y = (x * y)⁻¹ := (i _).symm
    _ = y * x := by rw [mul_inv_rev, i, i]

/-- Two groups with the same finite number of elements in which every element other than `e` has order
`2` are isomorphic. -/
theorem iso_of_two {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : ∀ x : G, x ≠ 1 → orderOf x = 2) (hH : ∀ x : H, x ≠ 1 → orderOf x = 2)
    (h : Nat.card G = Nat.card H) : Nonempty (G ≃* H) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CommGroup G := { mul_comm := comm_of_two hG }
  let _ : CommGroup H := { mul_comm := comm_of_two hH }
  have sG (x : Additive G) : 2 • x = 0 := by
    change x.toMul ^ 2 = 1
    by_cases hx : x.toMul = 1
    · rw [hx, one_pow]
    · rw [← hG _ hx, pow_orderOf_eq_one]
  have sH (x : Additive H) : 2 • x = 0 := by
    change x.toMul ^ 2 = 1
    by_cases hx : x.toMul = 1
    · rw [hx, one_pow]
    · rw [← hH _ hx, pow_orderOf_eq_one]
  let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule sG
  let _ : Module (ZMod 2) (Additive H) := AddCommGroup.zmodModule sH
  have : Finite (Additive G) := ‹Finite G›
  have : Finite (Additive H) := ‹Finite H›
  have cG := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive G)
  have cH := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive H)
  have e : Nat.card (Additive G) = Nat.card (Additive H) := h
  rw [cG, cH, Nat.card_zmod] at e
  have r := Nat.pow_right_injective le_rfl e
  exact ⟨MulEquiv.toAdditive.symm (LinearEquiv.ofFinrankEq (Additive G) (Additive H) r).toAddEquiv⟩

/-- `…/all-of-order-three`. Two groups with `27` elements in which every element other than `e` has
order `3` need not be isomorphic.
The explanation: the triples of residues modulo `3` with addition, and the same triples with the
product `(x, y, z)(x', y', z') = (x + x', y + y', z + z' + xy')`, are two such groups, and the second
is not commutative, by the two given products. The formula for the third power is right, and the third
power is `(0, 0, 0)`. If every element other than `e` has order `2`, the group is commutative, and two
such groups with the same finite number of elements are isomorphic. -/
theorem all_of_order_three :
    (¬ ∀ (G H : Type) [Group G] [Group H], Nat.card G = 27 → Nat.card H = 27 →
      (∀ x : G, x ≠ 1 → orderOf x = 3) → (∀ x : H, x ≠ 1 → orderOf x = 3) →
      Nonempty (G ≃* H)) ∧
    (Nat.card (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) = 27 ∧
      (∀ x : Multiplicative (ZMod 3 × ZMod 3 × ZMod 3), x ≠ 1 → orderOf x = 3) ∧
      Nat.card Triples = 27 ∧ (∀ x : Triples, x ≠ 1 → orderOf x = 3) ∧
      IsEmpty (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) ≃* Triples)) ∧
    (∀ x y z x' y' z' : ZMod 3,
      (⟨x, y, z⟩ * ⟨x', y', z'⟩ : Triples) = ⟨x + x', y + y', z + z' + x * y'⟩) ∧
    (∀ x y z : ZMod 3, (⟨x, y, z⟩ : Triples) ^ 3 = ⟨3 * x, 3 * y, 3 * z + 3 * x * y⟩ ∧
      (⟨x, y, z⟩ : Triples) ^ 3 = ⟨0, 0, 0⟩) ∧
    ((⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ : Triples) = ⟨1, 1, 1⟩ ∧
      (⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ : Triples) = ⟨1, 1, 0⟩ ∧ ¬ ∀ a b : Triples, a * b = b * a) ∧
    (∀ (G : Type*) [Group G], (∀ x : G, x ≠ 1 → orderOf x = 2) → ∀ x y : G, x * y = y * x) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H],
      (∀ x : G, x ≠ 1 → orderOf x = 2) → (∀ x : H, x ≠ 1 → orderOf x = 2) →
      Nat.card G = Nat.card H → Nonempty (G ≃* H)) := by
  have three : (3 : ZMod 3) = 0 := by decide
  have t3 (x y z : ZMod 3) : (⟨x, y, z⟩ : Triples) ^ 3 = ⟨0, 0, 0⟩ := by
    rw [Triples.cube, three]; simp
  have tO := order_three (G := Triples) fun a => t3 a.x a.y a.z
  have aO := order_three (G := Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) (by decide)
  have aC : Nat.card (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) = 27 := by
    change Nat.card (ZMod 3 × ZMod 3 × ZMod 3) = 27
    simp
  have nc : ¬ ∀ a b : Triples, a * b = b * a := fun h =>
    absurd (h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩) (by decide)
  have ni : IsEmpty (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) ≃* Triples) :=
    ⟨fun e => nc fun a b => (TwentyAndTwentyEight.comm_congr e).1 (fun x y => mul_comm x y) a b⟩
  refine ⟨fun h => ?_, ⟨aC, aO, Triples.card, tO, ni⟩, fun _ _ _ _ _ _ => rfl,
    fun x y z => ⟨Triples.cube x y z, t3 x y z⟩, ⟨by decide, by decide, nc⟩,
    fun G _ h => comm_of_two h, fun G H _ _ _ _ => iso_of_two⟩
  obtain ⟨e⟩ := h _ _ aC Triples.card aO tO
  exact ni.false e

/-! ### What cyclic groups can see -/

/-- The homomorphism from a cyclic group with `n` elements and the generator `c` that sends `c` to a
given `x` with `xⁿ = e`, and only it. -/
theorem homs_bijective {K G : Type*} [Group K] [Group G] {n : ℕ} (hn : 0 < n)
    (hK : Nat.card K = n) (c : K) (hc : ∀ k, k ∈ Subgroup.zpowers c) :
    ∃ F : (K →* G) → {x : G // x ^ n = 1}, (∀ f, (F f : G) = f c) ∧ Function.Bijective F := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have o : orderOf c = n := (orderOf_eq_card_of_forall_mem_zpowers hc).trans hK
  refine ⟨fun f => ⟨f c, by rw [← map_pow, ← o, pow_orderOf_eq_one, map_one]⟩, fun _ => rfl,
    fun f g h => ?_, fun x => ?_⟩
  · have h : f c = g c := congrArg Subtype.val h
    ext k
    obtain ⟨m, rfl⟩ := hc k
    change f (c ^ m) = g (c ^ m)
    rw [map_zpow, map_zpow, h]
  · exact ⟨monoidHomOfForallMemZpowers hc (orderOf_dvd_of_pow_eq_one (by rw [o]; exact x.2)),
      Subtype.ext (monoidHomOfForallMemZpowers_apply_gen hc _)⟩

/-- The number of homomorphisms from a cyclic group with `n` elements. If there are infinitely many, both
sides are `0`. -/
theorem homs_card (K G : Type*) [Group K] [Group G] [IsCyclic K] {n : ℕ} (hn : 0 < n)
    (hK : Nat.card K = n) : Nat.card (K →* G) = Nat.card {x : G // x ^ n = 1} := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := K)
  obtain ⟨F, -, hF⟩ := homs_bijective (G := G) hn hK c hc
  exact Nat.card_congr (Equiv.ofBijective F hF)

/-- The number of solutions of `xⁿ = e` is the sum of the numbers of elements of the orders that
divide `n`. -/
theorem solutions {G : Type*} [Group G] [Finite G] {n : ℕ} (hn : 0 < n) :
    Nat.card {x : G // x ^ n = 1} = ∑ d ∈ n.divisors, count G d := by
  classical
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (sum_card_orderOf_eq_card_pow_eq_one hn.ne').symm.trans ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- In a finite group no element has infinite order, for which `orderOf` is `0`. -/
theorem count_zero (G : Type*) [Group G] [Finite G] : count G 0 = 0 := by
  rw [count, Nat.card_eq_zero]
  exact .inl ⟨fun g => (orderOf_pos g.1).ne' g.2⟩

/-- The claim `m1` of the reading. Let `K` be a cyclic group with `n` elements, `n` positive, that is
generated by `c`, and let `G` be a group, finite or not. Then `f ↦ f(c)` is a bijection from the
homomorphisms `K → G` to the `x` in `G` with `xⁿ = e`. For finite groups `G` and `H` the numbers of
elements of each order agree exactly if for each positive `n` there are equally many homomorphisms
from a cyclic group with `n` elements to `G` and to `H`. Here "a cyclic group" may be read as "the
residues modulo `n`" or as "every cyclic group with `n` elements": the numbers are the same. -/
theorem claim_homs_from_cyclic :
    (∀ (K G : Type*) [Group K] [Group G] (n : ℕ), 0 < n → Nat.card K = n →
      ∀ c : K, (∀ k, k ∈ Subgroup.zpowers c) →
      ∃ F : (K →* G) → {x : G // x ^ n = 1}, (∀ f, (F f : G) = f c) ∧ Function.Bijective F) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H],
      (∀ n, count G n = count H n) ↔
        ∀ n, 0 < n → Nat.card (C n →* G) = Nat.card (C n →* H)) ∧
    (∀ (K G : Type*) [Group K] [Group G] [IsCyclic K] (n : ℕ), 0 < n → Nat.card K = n →
      Nat.card (K →* G) = Nat.card (C n →* G)) := by
  refine ⟨fun K G _ _ n hn hK c hc => homs_bijective hn hK c hc, fun G H _ _ _ _ => ⟨?_, ?_⟩,
    fun K G _ _ _ n hn hK => ?_⟩
  · intro h n hn
    rw [homs_card _ _ hn (TwoRunsPSquaredQ.card_C n), homs_card _ _ hn (TwoRunsPSquaredQ.card_C n),
      solutions hn, solutions hn]
    exact Finset.sum_congr rfl fun d _ => h d
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [count_zero, count_zero]
      · have e := h n hn
        rw [homs_card _ _ hn (TwoRunsPSquaredQ.card_C n),
          homs_card _ _ hn (TwoRunsPSquaredQ.card_C n), solutions hn, solutions hn,
          ← Nat.insert_self_properDivisors hn.ne',
          Finset.sum_insert Nat.self_notMem_properDivisors,
          Finset.sum_insert Nat.self_notMem_properDivisors,
          Finset.sum_congr rfl fun d hd => ih d (Nat.mem_properDivisors.1 hd).2] at e
        exact Nat.add_right_cancel e
  · rw [homs_card K G hn hK, homs_card _ _ hn (TwoRunsPSquaredQ.card_C n)]

end Arche.Drills.Items.CountingOrders
