import Arche.Lessons.CountingInvolutions.BrauerFowler
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.small-simple.brauer-fowler.one-involution`. The theorem of Brauer
and Fowler is taken from `Arche.Lessons.CountingInvolutions.BrauerFowler`. The points `1, 2, 3, 4` of the drills are
`0, 1, 2, 3` here, and `swap 0 1` is the exchange `(1 2)`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.OneInvolution

open Subgroup Equiv
open Arche.Lessons.CountingInvolutions.BrauerFowler (order_bound central_case)

/-- The conjugates of `t`. -/
def conjugates {G : Type*} [Group G] (t : G) : Set G := {x | ∃ g : G, g * t * g⁻¹ = x}

/-- The elements that commute with `t`. -/
def commuting {G : Type*} [Group G] (t : G) : Set G := {x | x * t = t * x}

/-- They form the centraliser. -/
theorem card_commuting {G : Type*} [Group G] (t : G) : Nat.card (centralizer {t}) = (commuting t).ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => mem_centralizer_singleton_iff)

/-- Having order `2`, as an equation. -/
theorem order_two {G : Type*} [Group G] (x : G) : orderOf x = 2 ↔ x * x = 1 ∧ x ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff, pow_two]

/-- Counting the elements with a property that can be decided. -/
theorem count {α : Type*} [Fintype α] (S : Set α) (q : α → Prop) [DecidablePred q] (h : ∀ x, x ∈ S ↔ q x) :
    S.ncard = (Finset.univ.filter q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [h]

/-! ### Commuting and conjugate -/

/-- Drill `dev.grp.small-simple.brauer-fowler.one-involution/two-kinds-in-s4`. Among the `24` permutations of four
things `(1 2)(3 4)` and `(1 2)` have order `2`; the first has `3` conjugates and commutes with `8` elements, the second
has `6` conjugates and commutes with `4`. Two permutations are conjugate exactly if their cycles have the same
lengths. -/
theorem two_kinds_in_s4 :
    ((conjugates (swap 0 1 * swap 2 3 : Perm (Fin 4))).ncard = 3 ∧
      (commuting (swap 0 1 * swap 2 3 : Perm (Fin 4))).ncard = 8 ∧
      (conjugates (swap 0 1 : Perm (Fin 4))).ncard = 6 ∧ (commuting (swap 0 1 : Perm (Fin 4))).ncard = 4) ∧
    (orderOf (swap 0 1 * swap 2 3 : Perm (Fin 4)) = 2 ∧ orderOf (swap 0 1 : Perm (Fin 4)) = 2 ∧
      Nat.card (Perm (Fin 4)) = 24 ∧ 24 / 3 = 8 ∧ 24 / 6 = 4) ∧
    ∀ s t : Perm (Fin 4), t ∈ conjugates s ↔ s.cycleType = t.cycleType := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨(order_two _).2 (by decide), (order_two _).2 (by decide), ?_, by norm_num, by norm_num⟩,
    fun s t => ?_⟩
  · rw [count _ (fun x => ∃ g : Perm (Fin 4), g * (swap 0 1 * swap 2 3) * g⁻¹ = x) fun _ => Iff.rfl]; decide +kernel
  · rw [count _ (fun x => x * (swap 0 1 * swap 2 3) = swap 0 1 * swap 2 3 * x) fun _ => Iff.rfl]; decide +kernel
  · rw [count _ (fun x => ∃ g : Perm (Fin 4), g * swap 0 1 * g⁻¹ = x) fun _ => Iff.rfl]; decide +kernel
  · rw [count _ (fun x => x * swap 0 1 = swap 0 1 * x) fun _ => Iff.rfl]; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  · exact isConj_iff.symm.trans Perm.isConj_iff_cycleType_eq

/-! ### Turn into the inverse -/

/-- Drill `dev.grp.small-simple.brauer-fowler.one-involution/other-orders`. In every group, for `x` of order `2` and `y`
of order `3`, conjugation by `x` sends `xy` to `yx`, the inverse of `xy` is `y⁻¹x`, and the two are different. -/
theorem other_orders (G : Type*) [Group G] (x y : G) (hx : orderOf x = 2) (hy : orderOf y = 3) :
    x * (x * y) * x⁻¹ ≠ (x * y)⁻¹ ∧ x * (x * y) * x⁻¹ = y * x ∧ (x * y)⁻¹ = y⁻¹ * x ∧ y ≠ y⁻¹ := by
  have xx := ((order_two x).1 hx).1
  have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_left xx
  have a : x * (x * y) * x⁻¹ = y * x := by rw [← mul_assoc, xx, one_mul, xi]
  have b : (x * y)⁻¹ = y⁻¹ * x := by rw [mul_inv_rev, xi]
  have c : y ≠ y⁻¹ := fun h => by
    have : y ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h]; exact mul_inv_cancel y
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one this)
    omega
  exact ⟨fun h => c (mul_right_cancel (a.symm.trans (h.trans b))), a, b, c⟩

/-! ### In how many ways? -/

/-- The pairs `(x, y)` of elements of order `2` with `xy = g`. -/
def ways {G : Type*} [Group G] (g : G) : Set (G × G) := {q | orderOf q.1 = 2 ∧ orderOf q.2 = 2 ∧ q.1 * q.2 = g}

/-- They can be counted by a search. -/
theorem ways_count {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) : (ways g).ncard =
    (Finset.univ.filter fun q : G × G => (q.1 * q.1 = 1 ∧ q.1 ≠ 1) ∧ (q.2 * q.2 = 1 ∧ q.2 ≠ 1) ∧ q.1 * q.2 = g).card :=
  count _ _ fun q => by
    rw [← order_two, ← order_two]; rfl

/-- The group `{e, (1 2), (3 4), (1 2)(3 4)}`. -/
def four : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3}
  one_mem' := .inl rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> decide

instance : DecidablePred (· ∈ four) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3))

/-- The element `(1 2)(3 4)` of this group. -/
def both : four := ⟨swap 0 1 * swap 2 3, .inr (.inr (.inr rfl))⟩

/-- Drill `dev.grp.small-simple.brauer-fowler.one-involution/ways-to-write`. The three numbers are `5`, `3` and `2`. In
the first row `r k` with `k ≠ 0` is any rotation of the pentagon except the identity. The first factors: the five
reflections `sr i`; the three exchanges; and `(1 2)` and `(3 4)`. -/
theorem ways_to_write :
    ((∀ k : ZMod 5, k ≠ 0 → (ways (DihedralGroup.r k)).ncard = 5) ∧
      (ways (swap 0 1 * swap 1 2 : Perm (Fin 3))).ncard = 3 ∧ (ways both).ncard = 2) ∧
    ((swap 0 1 * swap 1 2 : Perm (Fin 3)) 0 = 1 ∧ (swap 0 1 * swap 1 2 : Perm (Fin 3)) 1 = 2 ∧
      (swap 0 1 * swap 1 2 : Perm (Fin 3)) 2 = 0) ∧
    (∀ k : ZMod 5, k ≠ 0 → ∀ x : DihedralGroup 5,
      (∃ y, (x, y) ∈ ways (DihedralGroup.r k)) ↔ ∃ i, x = DihedralGroup.sr i) ∧
    (∀ x : Perm (Fin 3), (∃ y, (x, y) ∈ ways (swap 0 1 * swap 1 2 : Perm (Fin 3))) ↔
      x = swap 0 1 ∨ x = swap 0 2 ∨ x = swap 1 2) ∧
    ∀ x : four, (∃ y, (x, y) ∈ ways both) ↔ (x : Perm (Fin 4)) = swap 0 1 ∨ (x : Perm (Fin 4)) = swap 2 3 := by
  have m : ∀ {G : Type} [Group G] (g x : G), (∃ y, (x, y) ∈ ways g) ↔
      ∃ y, (x * x = 1 ∧ x ≠ 1) ∧ (y * y = 1 ∧ y ≠ 1) ∧ x * y = g := fun g x =>
    exists_congr fun y => by rw [← order_two, ← order_two]; rfl
  refine ⟨⟨fun k => ?_, ?_, ?_⟩, by decide, fun k => ?_, fun x => ?_, fun x => ?_⟩
  · rw [ways_count]; revert k; decide +kernel
  · rw [ways_count]; decide +kernel
  · rw [ways_count]; decide +kernel
  · simp only [m]; revert k; decide +kernel
  · rw [m]; revert x; decide +kernel
  · rw [m]; revert x; decide +kernel

/-- The matrices with three rows and columns, entries modulo `2` and determinant `1`. -/
abbrev M : Type := Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)

/-- `M` has `168` elements, and `21` of them have order `2`. -/
theorem matrices : Nat.card M = 168 ∧ {x : M | orderOf x = 2}.ncard = 21 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [count _ (fun x : M => x * x = 1 ∧ x ≠ 1) order_two]; decide +kernel

/-- Drill `dev.grp.small-simple.brauer-fowler.one-involution/pairs-in-168`. In every group with `168` elements of which
`21` have order `2` there are `420` pairs of different elements of order `2`; none of the products is `e`; `167` elements
are different from `e`; and some element is the product of at least `3` of the pairs. Such a group exists. The numbers
`420` and `167` alone do not give `4`: some function from a set with `420` elements to a set with `167` elements takes
no value more than `3` times. -/
theorem pairs_in_168 :
    (∀ (G : Type*) [Group G], Nat.card G = 168 → {x : G | orderOf x = 2}.ncard = 21 →
      {q : G × G | orderOf q.1 = 2 ∧ orderOf q.2 = 2 ∧ q.1 ≠ q.2}.ncard = 420 ∧ {g : G | g ≠ 1}.ncard = 167 ∧
      (∃ g : G, g ≠ 1 ∧ 3 ≤ {q : G × G | (orderOf q.1 = 2 ∧ orderOf q.2 = 2 ∧ q.1 ≠ q.2) ∧ q.1 * q.2 = g}.ncard) ∧
      ∀ x y : G, orderOf x = 2 → orderOf y = 2 → x ≠ y → x * y ≠ 1) ∧
    (21 * 20 = 420 ∧ 2 * 167 = 334 ∧ 420 > 334 ∧ 420 ≤ 3 * 167) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 168 ∧ {x : G | orderOf x = 2}.ncard = 21) ∧
    ∃ (A B : Type) (f : A → B), Nat.card A = 420 ∧ Nat.card B = 167 ∧ ∀ b : B, {a : A | f a = b}.ncard ≤ 3 := by
  classical
  refine ⟨fun G _ hG h21 => ?_, by norm_num, ⟨M, inferInstance, matrices.1, matrices.2⟩,
    Fin 420, Fin 167, fun a => ⟨a / 3, by omega⟩, Nat.card_fin _, Nat.card_fin _, fun b => ?_⟩
  swap
  · have sub : (fun a : Fin 420 => (a : ℕ)) '' {a | (⟨a / 3, by omega⟩ : Fin 167) = b} ⊆
        (Finset.Ico (3 * (b : ℕ)) (3 * b + 3) : Finset ℕ) := by
      rintro _ ⟨a, h, rfl⟩
      have h : (a : ℕ) / 3 = b := congrArg Fin.val h
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    have le := Set.ncard_le_ncard sub (Finset.finite_toSet _)
    rwa [Set.ncard_image_of_injective _ Fin.val_injective, Set.ncard_coe_finset, Nat.card_Ico,
      Nat.add_sub_cancel_left] at le
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have := Fintype.ofFinite G
  let I : Finset G := Finset.univ.filter fun x => orderOf x = 2
  have cI : I.card = 21 := by rw [← h21, count _ (fun x : G => orderOf x = 2) fun _ => Iff.rfl]
  have mI : ∀ q : G × G, q ∈ I.offDiag ↔ orderOf q.1 = 2 ∧ orderOf q.2 = 2 ∧ q.1 ≠ q.2 := fun q => by
    simp [I, Finset.mem_offDiag]
  have cp : I.offDiag.card = 420 := by rw [Finset.offDiag_card, cI]
  have co : (Finset.univ.erase (1 : G)).card = 167 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card, hG]
  have ne : ∀ x y : G, orderOf x = 2 → orderOf y = 2 → x ≠ y → x * y ≠ 1 := fun x y _ hy n h =>
    n ((eq_inv_of_mul_eq_one_left h).trans (inv_eq_of_mul_eq_one_left ((order_two y).1 hy).1))
  refine ⟨?_, ?_, ?_, ne⟩
  · rw [← cp, ← Set.ncard_coe_finset]
    congr 1; ext q; exact (mI q).symm
  · rw [← co, ← Set.ncard_coe_finset]
    congr 1; ext g; simp
  · obtain ⟨g, hg, lt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := I.offDiag)
      (t := Finset.univ.erase (1 : G)) (f := fun q => q.1 * q.2) (n := 2)
      (fun q hq => Finset.mem_erase.2 ⟨ne _ _ ((mI q).1 hq).1 ((mI q).1 hq).2.1 ((mI q).1 hq).2.2,
        Finset.mem_univ _⟩) (by rw [cp, co]; norm_num)
    refine ⟨g, (Finset.mem_erase.1 hg).1, lt.trans_eq ?_⟩
    rw [← Set.ncard_coe_finset]
    congr 1; ext q
    rw [Finset.mem_coe, Finset.mem_filter, mI]; rfl

/-! ### What is bounded? -/

/-- Twice a residue modulo an odd number is `0` only for the residue `0`. -/
theorem double {n : ℕ} (h : Odd n) (k : ZMod n) (e : k + k = 0) : k = 0 := by
  have u : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 h)
  exact u.mul_right_eq_zero.1 (by rw [two_mul]; exact e)

/-- In the group of the symmetries of a regular polygon with an odd number of sides a reflection commutes only with `e`
and itself. -/
theorem polygon {n : ℕ} (h : Odd n) (i : ZMod n) :
    orderOf (DihedralGroup.sr i) = 2 ∧ commuting (DihedralGroup.sr i) = {1, DihedralGroup.sr i} := by
  refine ⟨DihedralGroup.orderOf_sr i, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hx : x * DihedralGroup.sr i = DihedralGroup.sr i * x := hx
    cases x with
    | r k =>
      rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hx
      have := DihedralGroup.sr.inj hx
      left
      rw [double h k (by linear_combination -this), DihedralGroup.one_def]
    | sr k =>
      rw [DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_sr] at hx
      have := DihedralGroup.r.inj hx
      right
      have := double h (i - k) (by linear_combination this)
      rw [Set.mem_singleton_iff, sub_eq_zero.1 this]
  · rintro (rfl | rfl)
    · exact (one_mul _).trans (mul_one _).symm
    · rfl

/-- The rotations of a regular polygon. -/
def rotations (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := Set.range DihedralGroup.r
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, rfl⟩

/-- Drill `dev.grp.small-simple.brauer-fowler.one-involution/without-simple`. There is no such number: for every `N` some
finite group with more than `N` elements has an element of order `2` that commutes only with `e` and itself. The example
is the group of the `2n` symmetries of a regular polygon with an odd number `n` of sides, and any reflection. For
`n > 1` the rotations are a normal subgroup different from `{e}` and the whole group. In a finite simple group there is a
bound: by the theorem of Brauer and Fowler the order is at most `7!`. -/
theorem without_simple :
    (∀ N : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G) (t : G), orderOf t = 2 ∧ commuting t = {1, t} ∧
      N < Nat.card G) ∧
    (∀ n : ℕ, Odd n → Nat.card (DihedralGroup n) = 2 * n ∧ (∀ i : ZMod n, orderOf (DihedralGroup.sr i) = 2 ∧
      commuting (DihedralGroup.sr i) = {1, DihedralGroup.sr i}) ∧ (rotations n).Normal ∧
      (1 < n → rotations n ≠ ⊥ ∧ rotations n ≠ ⊤)) ∧
    ∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G] (t : G), orderOf t = 2 → commuting t = {1, t} →
      Nat.card G ≤ Nat.factorial 7 := by
  refine ⟨fun N => ?_, fun n hn => ⟨DihedralGroup.nat_card, polygon hn, ⟨?_⟩, fun h1 => ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun G _ _ _ t ht h => ?_⟩
  · have : NeZero (2 * N + 1) := ⟨by omega⟩
    have p := polygon (n := 2 * N + 1) ⟨N, rfl⟩ 0
    exact ⟨DihedralGroup (2 * N + 1), inferInstance, inferInstance, _, p.1, p.2, by rw [DihedralGroup.nat_card]; omega⟩
  · rintro _ ⟨a, rfl⟩ (k | k)
    · exact ⟨a, by simp [DihedralGroup.inv_r]⟩
    · exact ⟨-a, by simp [DihedralGroup.inv_sr]⟩
  · have : Fact (1 < n) := ⟨h1⟩
    have m : DihedralGroup.r (1 : ZMod n) ∈ rotations n := ⟨1, rfl⟩
    rw [h, mem_bot, DihedralGroup.one_def] at m
    exact one_ne_zero (DihedralGroup.r.inj m)
  · obtain ⟨a, ha⟩ := (h ▸ mem_top _ : DihedralGroup.sr (0 : ZMod n) ∈ rotations n)
    exact nomatch ha
  · by_cases c : t ∈ center G
    · rw [central_case t ht c]; decide
    · have := order_bound t ht c
      rwa [card_commuting, h, Set.ncard_pair ((order_two t).1 ht).2.symm] at this

/-- Up to isomorphism there are only finitely many groups with at most `N` elements: among infinitely many of them two
are isomorphic. -/
theorem two_isomorphic {ι : Type*} [Infinite ι] (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)] (N : ℕ)
    (h : ∀ i, Nat.card (G i) ≤ N) : ∃ i j, i ≠ j ∧ Nonempty (G i ≃* G j) := by
  let T := (n : Fin (N + 1)) × (Fin n → Fin n → Fin n)
  let e : ∀ i, G i ≃ Fin (Nat.card (G i)) := fun i => Finite.equivFin (G i)
  let f : ι → T := fun i => ⟨⟨Nat.card (G i), Nat.lt_succ_of_le (h i)⟩, fun a b => e i ((e i).symm a * (e i).symm b)⟩
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨i, j, ne, ?_⟩
  have key : ∀ (m n : Fin (N + 1)) (a : Fin m → Fin m → Fin m) (b : Fin n → Fin n → Fin n),
      (⟨m, a⟩ : T) = ⟨n, b⟩ → ∃ c : Fin m ≃ Fin n, ∀ x y, c (a x y) = b (c x) (c y) := by
    rintro m n a b h
    cases h
    exact ⟨Equiv.refl _, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ := key _ _ _ _ eq
  refine ⟨⟨(e i).trans (c.trans (e j).symm), fun x y => ?_⟩⟩
  have := hc (e i x) (e i y)
  simp only [Equiv.symm_apply_apply] at this
  change (e j).symm (c (e i (x * y))) = (e j).symm (c (e i x)) * (e j).symm (c (e i y))
  rw [this, Equiv.symm_apply_apply]

/-- The matrices with two rows and columns, entries modulo `7` and determinant `1`. -/
abbrev SL : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)

/-- The same matrices, where `A` and `-A` count as the same. -/
abbrev PSL : Type := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)

/-- The matrix with the rows `(0, 1)` and `(-1, 0)`. -/
def w : SL := ⟨!![0, 1; -1, 0], by decide⟩

/-- The matrix with the rows `(1, 1)` and `(0, 1)`. -/
def u : SL := ⟨!![1, 1; 0, 1], by decide⟩

/-- The matrices that commute with all others are `1` and `-1`. -/
theorem centre_SL (A : SL) : A ∈ center SL ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    have key : ∀ A : SL, w * A = A * w → u * A = A * u → A = 1 ∨ A = -1 := by decide +kernel
    exact key A (mem_center_iff.1 h w) (mem_center_iff.1 h u)
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_center_iff.2 fun g => by rw [mul_neg, neg_mul, mul_one, one_mul]

/-- The map that identifies `A` and `-A`. -/
def cl : SL →* PSL := QuotientGroup.mk' (center SL)

/-- When two matrices give the same element. -/
theorem cl_eq (A B : SL) : cl A = cl B ↔ A⁻¹ * B = 1 ∨ A⁻¹ * B = -1 := by
  rw [← centre_SL]; exact QuotientGroup.eq

/-- There are `336` matrices, and two of them commute with all others. -/
theorem card_SL : Nat.card SL = 336 ∧ Nat.card (center SL) = 2 := by
  constructor
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · have : (center SL : Set SL).ncard = 2 := by
      rw [count _ (fun A : SL => A = 1 ∨ A = -1) centre_SL]; decide +kernel
    exact this

/-- The group `PSL` has `168` elements. -/
theorem card_PSL : Nat.card PSL = 168 := by
  have h : Nat.card SL = Nat.card PSL * Nat.card (center SL) := card_eq_card_quotient_mul_card_subgroup (center SL)
  rw [card_SL.1, card_SL.2] at h
  omega

/-- For sixteen matrices `A` the classes of `A` and `w` commute. -/
theorem sixteen : Nat.card ((centralizer {cl w}).comap cl) = 16 := by
  have m : ∀ A : SL, A ∈ (((centralizer {cl w}).comap cl : Subgroup SL) : Set SL) ↔
      ((A * w)⁻¹ * (w * A) = 1 ∨ (A * w)⁻¹ * (w * A) = -1) := fun A => by
    rw [SetLike.mem_coe, mem_comap, mem_centralizer_singleton_iff, commute_iff_eq, ← map_mul, ← map_mul, cl_eq]
  have : (((centralizer {cl w}).comap cl : Subgroup SL) : Set SL).ncard = 16 := by
    rw [count _ _ m]; decide +kernel
  exact this

/-- The group `PSL` is simple, by the theorem in Mathlib for fields with at least four elements. -/
theorem simple_PSL : IsSimpleGroup PSL := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h : 4 ≤ Nat.card (ZMod 7) := by rw [Nat.card_zmod]; norm_num
  exact Matrix.ProjectiveSpecialLinearGroup.rank_two_simple h

/-- The group `PSL` is simple and has `168` elements, and the class of `w` has order `2` and commutes with exactly eight
elements. -/
theorem example_168 : IsSimpleGroup PSL ∧ Nat.card PSL = 168 ∧ orderOf (cl w) = 2 ∧
    (commuting (cl w)).ncard = 8 := by
  have eight : (commuting (cl w)).ncard = 8 := by
    have ind : ((centralizer {cl w}).comap cl).index = (centralizer {cl w}).index :=
      index_comap_of_surjective _ (QuotientGroup.mk'_surjective (center SL))
    have m1 := ((centralizer {cl w}).comap cl).index_mul_card
    have m2 := (centralizer {cl w}).index_mul_card
    rw [ind, sixteen, card_SL.1] at m1
    rw [card_PSL, card_commuting] at m2
    generalize (centralizer {cl w}).index = i at m1 m2
    generalize (commuting (cl w)).ncard = c at m2 ⊢
    obtain rfl : i = 21 := by omega
    omega
  have sq : cl w * cl w = 1 := by rw [← map_mul, ← map_one cl, cl_eq]; decide +kernel
  have ne : cl w ≠ 1 := by rw [← map_one cl, Ne, cl_eq]; decide +kernel
  have two : orderOf (cl w) = 2 := (order_two _).2 ⟨sq, ne⟩
  exact ⟨simple_PSL, card_PSL, two, eight⟩

/-- An abelian group with an element that commutes with exactly eight has eight elements, and is not simple. -/
theorem ab {G : Type*} [Group G] (t : G) (c : ∀ a b : G, a * b = b * a) (h : (commuting t).ncard = 8) :
    Nat.card G = 8 ∧ ¬ IsSimpleGroup G := by
  have u : commuting t = Set.univ := Set.eq_univ_of_forall fun x => c x t
  rw [u, Set.ncard_univ] at h
  refine ⟨h, fun s => ?_⟩
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := c }
  have : (Nat.card G).Prime := IsSimpleGroup.prime_card
  rw [h] at this
  exact absurd this (by norm_num)

/-- The bound of Brauer and Fowler for an element of order `2` that commutes with exactly eight. -/
theorem bound {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] (t : G) (ht : orderOf t = 2)
    (h : (commuting t).ncard = 8) : t ∉ center G ∧ Nat.card G ≤ Nat.factorial 127 := by
  have nc : t ∉ center G := fun c => by
    have a := central_case t ht c
    have b : (commuting t).ncard ≤ Nat.card G := by
      rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)
    omega
  refine ⟨nc, ?_⟩
  have := order_bound t ht nc
  rwa [card_commuting, h] at this

/-- Drill `dev.grp.small-simple.brauer-fowler.one-involution/finitely-many`. Among infinitely many finite simple groups in
each of which some element of order `2` commutes with exactly eight elements, two are isomorphic. The steps: such a
group is not abelian, since an abelian one would have eight elements, and no simple group has eight; and its order is
at most `(2 · 8² - 1)! = 127!`. The group `M` of matrices has `168` elements, and one of order `2` that commutes with
exactly eight; that `M` is simple is not proved here. -/
theorem finitely_many.{u, v, x} :
    (∀ (ι : Type x) [Infinite ι] (G : ι → Type v) [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, IsSimpleGroup (G i)],
      (∀ i, ∃ t : G i, orderOf t = 2 ∧ (commuting t).ncard = 8) → ∃ i j, i ≠ j ∧ Nonempty (G i ≃* G j)) ∧
    (∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] (t : G), orderOf t = 2 → (commuting t).ncard = 8 →
      (¬ ∀ a b : G, a * b = b * a) ∧ t ∉ center G ∧ Nat.card G ≤ Nat.factorial 127) ∧
    (∀ (G : Type u) [Group G] (t : G), (∀ a b : G, a * b = b * a) → (commuting t).ncard = 8 →
      Nat.card G = 8 ∧ ¬ IsSimpleGroup G) ∧
    2 * 8 ^ 2 - 1 = 127 ∧
    (IsSimpleGroup PSL ∧ Nat.card PSL = 168 ∧ ∃ t : PSL, orderOf t = 2 ∧ (commuting t).ncard = 8) := by
  refine ⟨fun ι _ G _ _ _ h => two_isomorphic G (Nat.factorial 127) fun i => ?_, fun G _ _ s t ht h => ?_,
    fun G _ t => ab t, by norm_num, example_168.1, example_168.2.1, _, example_168.2.2⟩
  · obtain ⟨t, ht, h⟩ := h i
    exact (bound t ht h).2
  · exact ⟨fun c => (ab t c h).2 s, bound t ht h⟩

end Arche.Drills.Items.OneInvolution
