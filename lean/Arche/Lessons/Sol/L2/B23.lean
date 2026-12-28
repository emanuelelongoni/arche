import Arche.Lessons.GroupProofs.Order.ModularSubgroupLattices
import Arche.Lessons.GroupProofs.Order.ModularChainLengths
import Arche.Lessons.GroupProofs.Order.DiamondIsomorphism
import Arche.Lessons.GroupProofs.Order.DistributiveLattices
import Arche.Lessons.GroupProofs.Order.DiamondCriterion
import Arche.Lessons.GroupProofs.Order.JoinsAndMaximalSubgroups
import Arche.Lessons.GroupProofs.Order.CyclicSubgroupsAsDivisors
import Arche.Lessons.CertFour.PermSmall.NormalS4
import Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Solutions to the exercises on the modular lattice (7 to 14)
-/

namespace Arche.Lessons.Sol.L2.B23

open scoped Pointwise
open Subgroup
open Arche.Lessons.GroupProofs.Order
open Arche.Lessons
open DihedralGroup

/-! ## The Klein subgroup of `D4` -/

abbrev D4 := DihedralGroup 4

def K1 : Subgroup D4 where
  carrier := {x | x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    change ∀ {x y : D4}, (x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) →
      (y = 1 ∨ y = r 2 ∨ y = sr 0 ∨ y = sr 2) →
      (x * y = 1 ∨ x * y = r 2 ∨ x * y = sr 0 ∨ x * y = sr 2)
    decide
  inv_mem' := by
    change ∀ {x : D4}, (x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) →
      (x⁻¹ = 1 ∨ x⁻¹ = r 2 ∨ x⁻¹ = sr 0 ∨ x⁻¹ = sr 2)
    decide

lemma mem_K1 (x : D4) : x ∈ K1 ↔ x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2 := Iff.rfl

lemma mem_zp2 {G : Type*} [Group G] {g : G} (hg : g * g = 1) (x : G) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
    have h2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two, hg]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, zpow_mul, h2, one_zpow]
    · right
      rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

lemma top_of_s_rs (J : Subgroup D4) (hs : sr 0 ∈ J) (hrs : sr 3 ∈ J) : J = ⊤ := by
  refine top_unique fun x _ => ?_
  have key : ∀ x : D4, ∃ k : Fin 4, x = (sr 0 * sr 3) ^ (k : ℕ) ∨ x = sr 0 * (sr 0 * sr 3) ^ (k : ℕ) := by
    decide
  obtain ⟨k, rfl | rfl⟩ := key x
  · exact pow_mem (mul_mem hs hrs) _
  · exact mul_mem hs (pow_mem (mul_mem hs hrs) _)

/-- The triple `⟨s⟩ ≤ K1`, `⟨rs⟩` in `D4`. -/
lemma triple :
    zpowers (sr 0 : D4) ≤ K1 ∧ zpowers (sr 3 : D4) ⊓ K1 = ⊥ ∧
    zpowers (sr 0 : D4) ⊔ (zpowers (sr 3 : D4) ⊓ K1) = zpowers (sr 0) ∧
    (zpowers (sr 0 : D4) ⊔ zpowers (sr 3)) ⊓ K1 = K1 ∧ zpowers (sr 0 : D4) ≠ K1 := by
  have h1 : zpowers (sr 0 : D4) ≤ K1 := zpowers_le.2 ((mem_K1 _).2 (by decide))
  have h2 : zpowers (sr 3 : D4) ⊓ K1 = ⊥ := by
    refine le_bot_iff.1 fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := hx
    change x ∈ zpowers (sr 3 : D4) at hx1
    change x ∈ K1 at hx2
    rw [mem_zp2 (by decide)] at hx1
    rcases hx1 with rfl | rfl
    · exact one_mem _
    · exact absurd ((mem_K1 _).1 hx2) (by decide)
  have h3 : zpowers (sr 0 : D4) ⊔ zpowers (sr 3) = ⊤ :=
    top_of_s_rs _ (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (mem_zpowers _))
  refine ⟨h1, h2, by rw [h2, sup_bot_eq], by rw [h3, top_inf_eq], fun h => ?_⟩
  have : (r 2 : D4) ∈ zpowers (sr 0 : D4) := h ▸ (mem_K1 _).2 (by decide)
  rw [mem_zp2 (by decide)] at this
  exact absurd this (by decide)

/-- x.grp.order.modular-lattice.07.solution -/
theorem ex07 :
    -- the join is the product set only when the subgroups permute
    (∀ (G : Type*) [Group G] (A B : Subgroup G),
      ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * B ↔ (A : Set G) * B = (B : Set G) * A) ∧
    -- in general the join is the set of alternating products
    (∀ (G : Type*) [Group G] (A B : Subgroup G) (x : G), x ∈ A ⊔ B ↔
      ∃ l : List (A × B), l ≠ [] ∧ (l.map fun p => (p.1 : G) * (p.2 : G)).prod = x) ∧
    -- the example in `D4`
    ((zpowers (sr 0 : D4) : Set D4) * (zpowers (sr 3 : D4) : Set D4) = {1, sr 0, sr 3, r 3} ∧
      (¬ ∃ J : Subgroup D4, (J : Set D4) = {1, sr 0, sr 3, r 3}) ∧
      zpowers (sr 0 : D4) ⊔ zpowers (sr 3) = ⊤) ∧
    -- step 2
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), H ≤ L →
      (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = ((H : Set G) * K) ∩ L) ∧
    -- steps 4 and 5 follow from 2 and 3
    (∀ (G : Type*) [Group G], (∀ A B : Subgroup G, ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * B) →
      ∀ H K L : Subgroup G, H ≤ L → H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
    -- the claim is false
    (¬ ∀ (G : Type) [Group G] (H K L : Subgroup G), H ≤ L → H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
    -- with permutability added, step 3 holds for the joins used and the argument goes through
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), H ≤ L → (H : Set G) * K = (K : Set G) * H →
      (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = ((K ⊓ L : Subgroup G) : Set G) * H →
      ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * K ∧
      ((H ⊔ (K ⊓ L) : Subgroup G) : Set G) = (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) ∧
      H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) := by
  have join : ∀ (G : Type _) [Group G] (A B : Subgroup G),
      (A : Set G) * B = (B : Set G) * A → ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * B :=
    fun G _ A B h => (JoinsAndMaximalSubgroups.join_eq_product_iff A B).2 h
  refine ⟨fun G _ A B => JoinsAndMaximalSubgroups.join_eq_product_iff A B,
    fun G _ A B x => (JoinsAndMaximalSubgroups.join_of_subgroups.{_, 0} G).2.1 A B x, ?_,
    fun G _ H K L h => ModularSubgroupLattices.dedekind H K L h, ?_, ?_, ?_⟩
  · have e : (zpowers (sr 0 : D4) : Set D4) * (zpowers (sr 3 : D4) : Set D4) = {1, sr 0, sr 3, r 3} := by
      have a : (zpowers (sr 0 : D4) : Set D4) = {1, sr 0} := by
        ext x; rw [SetLike.mem_coe, mem_zp2 (by decide)]; rfl
      have b : (zpowers (sr 3 : D4) : Set D4) = {1, sr 3} := by
        ext x; rw [SetLike.mem_coe, mem_zp2 (by decide)]; rfl
      have h : (sr 0 : D4) * sr 3 = r 3 := by decide
      rw [a, b]
      ext x
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, one_mul, mul_one, h]
      tauto
    refine ⟨e, ?_, top_of_s_rs _ (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (mem_zpowers _))⟩
    rintro ⟨J, hJ⟩
    have h3 : (sr 3 : D4) ∈ J := by rw [← SetLike.mem_coe, hJ]; simp
    have h0 : (sr 0 : D4) ∈ J := by rw [← SetLike.mem_coe, hJ]; simp
    have : (r 1 : D4) ∈ (J : Set D4) := by
      rw [top_of_s_rs J h0 h3]; trivial
    rw [hJ] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact absurd this (by decide)
  · intro G _ h3 H K L h
    refine SetLike.coe_injective ?_
    rw [coe_inf, h3, h3, ModularSubgroupLattices.dedekind H K L h]
  · intro h
    obtain ⟨h1, -, h3, h4, h5⟩ := triple
    have := h D4 _ (zpowers (sr 3)) _ h1
    rw [h3, h4] at this
    exact h5 this
  · intro G _ H K L h p q
    refine ⟨join G H K p, join G H (K ⊓ L) q, SetLike.coe_injective ?_⟩
    rw [coe_inf, join G H K p, join G H (K ⊓ L) q, ModularSubgroupLattices.dedekind H K L h]

lemma modular_of_permute_pair (G : Type*) [Group G] (H K L : Subgroup G) (h : H ≤ L)
    (p : (H : Set G) * K = (K : Set G) * H) : H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L := by
  have q : (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = ((K ⊓ L : Subgroup G) : Set G) * H := by
    have sub : ((K ⊓ L : Subgroup G) : Set G) * H ⊆ (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) := by
      rintro x ⟨k, hk, a, ha, rfl⟩
      have : k * a ∈ (H : Set G) * K := p ▸ ⟨k, hk.1, a, ha, rfl⟩
      obtain ⟨a', ha', k', hk', e⟩ := this
      have e' : a' * k' = k * a := e
      have : k' ∈ L := by
        have : k' = a'⁻¹ * (k * a) := by rw [← e']; group
        rw [this]
        exact mul_mem (inv_mem (h ha')) (mul_mem hk.2 (h ha))
      exact ⟨a', ha', k', ⟨hk', this⟩, e'⟩
    refine Set.Subset.antisymm ?_ sub
    have := Set.inv_subset_inv.2 sub
    simpa only [mul_inv_rev, inv_coe_set] using this
  refine SetLike.coe_injective ?_
  rw [coe_inf, (JoinsAndMaximalSubgroups.join_eq_product_iff _ _).2 p,
    (JoinsAndMaximalSubgroups.join_eq_product_iff _ _).2 q, ModularSubgroupLattices.dedekind H K L h]

/-- x.grp.order.modular-lattice.08.solution -/
theorem ex08 :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), H ≤ L → H.Normal →
      H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), H ≤ L → K.Normal →
      H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
    (¬ ∀ (G : Type) [Group G] (H K L : Subgroup G), H ≤ L → (K ⊓ L).Normal →
      H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
    (¬ ∀ (G : Type) [Group G] (H K L : Subgroup G), H ≤ L →
      (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = ((K ⊓ L : Subgroup G) : Set G) * H →
      H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), H ≤ L → (H : Set G) * K = (K : Set G) * H →
      H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
    -- the counterexample for (c) and (d): `H = ⟨s⟩`, `K = ⟨rs⟩`, `L = K1` in `D4`
    (zpowers (sr 0 : D4) ≤ K1 ∧ zpowers (sr 3 : D4) ⊓ K1 = ⊥ ∧
      (zpowers (sr 3 : D4) ⊓ K1).Normal ∧
      (zpowers (sr 0 : D4) : Set D4) * ((zpowers (sr 3 : D4) ⊓ K1 : Subgroup D4) : Set D4) =
        ((zpowers (sr 3 : D4) ⊓ K1 : Subgroup D4) : Set D4) * zpowers (sr 0 : D4) ∧
      zpowers (sr 0 : D4) ⊔ (zpowers (sr 3 : D4) ⊓ K1) ≠
        (zpowers (sr 0 : D4) ⊔ zpowers (sr 3)) ⊓ K1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := triple
  refine ⟨fun G _ H K L h n => ?_, fun G _ H K L h n => ?_, fun c => ?_, fun d => ?_,
    fun G _ H K L h p => modular_of_permute_pair G H K L h p,
    h1, h2, by rw [h2]; infer_instance, by rw [h2, coe_bot, Set.singleton_one, mul_one, one_mul],
    by rw [h3, h4]; exact h5⟩
  · exact modular_of_permute_pair G H K L h (by rw [← normal_mul, ← mul_normal, sup_comm])
  · exact modular_of_permute_pair G H K L h (by rw [← mul_normal H K, ← normal_mul K H, sup_comm])
  · have := c D4 _ (zpowers (sr 3)) _ h1 (by rw [h2]; infer_instance)
    rw [h3, h4] at this
    exact h5 this
  · have := d D4 _ (zpowers (sr 3)) _ h1 (by rw [h2, coe_bot, Set.singleton_one, mul_one, one_mul])
    rw [h3, h4] at this
    exact h5 this

/-! ## Exercise 9 -/

def R4 : Subgroup D4 := zpowers (r 1)

def Z4 : Subgroup D4 where
  carrier := {x | x = 1 ∨ x = r 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    change ∀ {x y : D4}, (x = 1 ∨ x = r 2) → (y = 1 ∨ y = r 2) → (x * y = 1 ∨ x * y = r 2)
    decide
  inv_mem' := by
    change ∀ {x : D4}, (x = 1 ∨ x = r 2) → (x⁻¹ = 1 ∨ x⁻¹ = r 2)
    decide

lemma mem_Z4 (x : D4) : x ∈ Z4 ↔ x = 1 ∨ x = r 2 := Iff.rfl

lemma mem_R4 (x : D4) : x ∈ R4 ↔ x = 1 ∨ x = r 1 ∨ x = r 2 ∨ x = r 3 := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
    rw [r_one_zpow]
    have : ∀ z : ZMod 4, (r z : D4) = 1 ∨ (r z : D4) = r 1 ∨ (r z : D4) = r 2 ∨ (r z : D4) = r 3 := by
      decide
    exact this _
  · have e : ∀ k : ℕ, (r 1 : D4) ^ k ∈ R4 := fun k => pow_mem (mem_zpowers _) k
    rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _
    · exact (show (r 1 : D4) ^ 2 = r 2 by decide) ▸ e 2
    · exact (show (r 1 : D4) ^ 3 = r 3 by decide) ▸ e 3

lemma card_of {G : Type*} [Group G] (H : Subgroup G) (s : Finset G) (h : ∀ x, x ∈ H ↔ x ∈ s) :
    Nat.card H = s.card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight h)

lemma card_Z4 : Nat.card Z4 = 2 := by
  rw [card_of Z4 {1, r 2} (fun x => by simp [mem_Z4])]; decide

lemma card_R4 : Nat.card R4 = 4 := by
  rw [card_of R4 {1, r 1, r 2, r 3} (fun x => by simp [mem_R4])]; decide

lemma card_K1 : Nat.card K1 = 4 := by
  rw [card_of K1 {1, r 2, sr 0, sr 2} (fun x => by simp [mem_K1])]; decide

lemma card_D4 : Nat.card D4 = 8 := by rw [nat_card]

lemma between {G : Type*} [Group G] [Finite G] (A B M : Subgroup G) (h1 : A ≤ M) (h2 : M ≤ B)
    (p : ℕ) (hp : p.Prime) (h : Nat.card B = p * Nat.card A) : M = A ∨ M = B := by
  have a := card_dvd_of_le h1
  have b := card_dvd_of_le h2
  obtain ⟨k, hk⟩ := a
  have pos : 0 < Nat.card A := Nat.card_pos
  rw [hk, h, mul_comm p] at b
  have : k ∣ p := Nat.dvd_of_mul_dvd_mul_left pos b
  rcases (Nat.dvd_prime hp).1 this with rfl | rfl
  · exact Or.inl (eq_of_le_of_card_ge h1 (by rw [hk, mul_one])).symm
  · exact Or.inr (eq_of_le_of_card_ge h2 (by rw [hk, h, mul_comm]))

/-- x.grp.order.modular-lattice.09.solution -/
theorem ex09 :
    -- (a)
    (Nat.gcd 20 6 = 2 ∧ Nat.lcm 20 6 = 60 ∧
      (∀ x : ℕ, (x ∣ 60 ∧ 2 ∣ x ∧ x ∣ 20) ↔ x ∈ ({2, 4, 10, 20} : Finset ℕ)) ∧
      (∀ x : ℕ, (x ∣ 60 ∧ 6 ∣ x ∧ x ∣ 60) ↔ x ∈ ({6, 12, 30, 60} : Finset ℕ)) ∧
      (Nat.lcm 2 6 = 6 ∧ Nat.lcm 4 6 = 12 ∧ Nat.lcm 10 6 = 30 ∧ Nat.lcm 20 6 = 60) ∧
      (Nat.gcd 6 20 = 2 ∧ Nat.gcd 12 20 = 4 ∧ Nat.gcd 30 20 = 10 ∧ Nat.gcd 60 20 = 20)) ∧
    -- (b)
    (R4.Normal ∧ K1.Normal ∧ Z4 = center D4 ∧ R4 ⊓ K1 = Z4 ∧ R4 ⊔ K1 = ⊤ ∧
      (R4 : Set D4) * (K1 : Set D4) = Set.univ ∧
      {N : Subgroup D4 | N.Normal ∧ Z4 ≤ N ∧ N ≤ R4} = {Z4, R4} ∧
      {N : Subgroup D4 | N.Normal ∧ K1 ≤ N ∧ N ≤ ⊤} = {K1, ⊤} ∧
      Z4 ≠ R4 ∧ K1 ≠ ⊤ ∧
      Z4 ⊔ K1 = K1 ∧ R4 ⊔ K1 = ⊤ ∧ K1 ⊓ R4 = Z4 ∧ (⊤ : Subgroup D4) ⊓ R4 = R4) ∧
    -- (c)
    (let a := DiamondIsomorphism.N5.a
     let b := DiamondIsomorphism.N5.b
     let c := DiamondIsomorphism.N5.c
     let o := DiamondIsomorphism.N5.zero
     let i := DiamondIsomorphism.N5.one
     c ⊓ b = o ∧ c ⊔ b = i ∧ Set.Icc (c ⊓ b) c = {o, a, c} ∧ Set.Icc b (c ⊔ b) = {b, i} ∧
     o ⊔ b = b ∧ a ⊔ b = i ∧ c ⊔ b = i ∧ b ⊓ c = o ∧ i ⊓ c = c ∧
     (¬ Set.InjOn (· ⊔ b) (Set.Icc (c ⊓ b) c)) ∧
     (¬ ∃ f, Set.BijOn f (Set.Icc (c ⊓ b) c) (Set.Icc b (c ⊔ b))) ∧
     (a ⊔ b) ⊓ c = c ∧ a ⊔ (b ⊓ c) = a ∧ c ≠ a) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, by decide, fun x => ?_, fun x => ?_, by decide, by decide⟩
    · constructor
      · rintro ⟨-, h2, h20⟩
        have := Nat.le_of_dvd (by norm_num) h20
        interval_cases x <;> simp_all <;> omega
      · intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl <;> norm_num
    · constructor
      · rintro ⟨-, h6, h60⟩
        have := Nat.le_of_dvd (by norm_num) h60
        obtain ⟨y, rfl⟩ := h6
        have : y ≤ 10 := by omega
        interval_cases y <;> simp_all
      · intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl <;> norm_num
  · have nR : R4.Normal := by
      refine ⟨fun x hx g => ?_⟩
      rw [mem_R4] at hx ⊢
      revert x g; decide
    have nK : K1.Normal := by
      refine ⟨fun x hx g => ?_⟩
      rw [mem_K1] at hx ⊢
      revert x g; decide
    have zR : Z4 ≤ R4 := fun x hx => (mem_R4 x).2 (by
      rcases (mem_Z4 x).1 hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h)))
    have zK : Z4 ≤ K1 := fun x hx => (mem_K1 x).2 (by
      rcases (mem_Z4 x).1 hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
    have inter : R4 ⊓ K1 = Z4 := by
      ext x
      rw [mem_inf, mem_R4, mem_K1, mem_Z4]
      revert x; decide
    have nZ : Z4.Normal := by
      refine ⟨fun x hx g => ?_⟩
      rw [mem_Z4] at hx ⊢
      revert x g; decide
    have cZR : Nat.card R4 = 2 * Nat.card Z4 := by rw [card_R4, card_Z4]
    have cKT : Nat.card (⊤ : Subgroup D4) = 2 * Nat.card K1 := by rw [card_top, card_D4, card_K1]
    have neZR : Z4 ≠ R4 := fun h => by rw [h, card_R4] at cZR; omega
    have neKT : K1 ≠ ⊤ := fun h => by rw [h, card_top, card_D4] at cKT; omega
    have join : R4 ⊔ K1 = ⊤ := by
      rcases between K1 ⊤ (R4 ⊔ K1) le_sup_right le_top 2 Nat.prime_two cKT with h | h
      · exfalso
        have : (r 1 : D4) ∈ K1 := h ▸ Subgroup.mem_sup_left (mem_zpowers _)
        exact absurd ((mem_K1 _).1 this) (by decide)
      · exact h
    refine ⟨nR, nK, ?_, inter, join, ?_, ?_, ?_, neZR, neKT, sup_eq_right.2 zK, join,
      by rw [inf_comm, inter], top_inf_eq _⟩
    · ext x
      rw [mem_Z4, mem_center_iff]
      revert x; decide
    · rw [← mul_normal R4 K1, join, coe_top]
    · ext N
      constructor
      · rintro ⟨-, h1, h2⟩
        exact between Z4 R4 N h1 h2 2 Nat.prime_two cZR
      · rintro (rfl | rfl)
        · exact ⟨nZ, le_rfl, zR⟩
        · exact ⟨nR, zR, le_rfl⟩
    · ext N
      constructor
      · rintro ⟨-, h1, h2⟩
        exact between K1 ⊤ N h1 h2 2 Nat.prime_two cKT
      · rintro (rfl | rfl)
        · exact ⟨nK, le_rfl, le_top⟩
        · exact ⟨inferInstance, le_top, le_rfl⟩
  · intro a b c o i
    obtain ⟨-, e1, e2, e3⟩ := DiamondIsomorphism.N5.intervals
    refine ⟨by decide, by decide, e1, e2, by decide, by decide, by decide, by decide, by decide,
      fun inj => ?_, fun ⟨f, hf⟩ => ?_, by decide, by decide, by decide⟩
    · have ha : a ∈ Set.Icc (c ⊓ b) c := by rw [e1]; simp [a, c]
      have hc : c ∈ Set.Icc (c ⊓ b) c := by rw [e1]; simp [a, c]
      exact absurd (inj ha hc (by decide)) (by decide)
    · apply e3
      rw [← hf.image_eq, hf.injOn.ncard_image]

/-! ## Maximal chains through a finite model -/

/-- The maximal chains of a finite relation. -/
def MaxF {n : ℕ} (R : Fin n → Fin n → Prop) (s : Finset (Fin n)) : Prop :=
  (∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b ∨ R b a) ∧
    ∀ x, (∀ a ∈ s, x ≠ a → R x a ∨ R a x) → x ∈ s

instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] : DecidablePred (MaxF R) :=
  fun s => by unfold MaxF; infer_instance

lemma maxF_iff {α : Type*} [LE α] {n : ℕ} (R : Fin n → Fin n → Prop) (f : Fin n → α)
    (bij : Function.Bijective f) (hf : ∀ i j, f i ≤ f j ↔ R i j) (s : Finset (Fin n)) :
    IsMaxChain (· ≤ ·) (f '' s) ↔ MaxF R s := by
  have chain : ∀ t : Set (Fin n), IsChain (· ≤ ·) (f '' t) ↔
      ∀ a ∈ t, ∀ b ∈ t, a ≠ b → R a b ∨ R b a := by
    intro t
    constructor
    · intro h a ha b hb ne
      have := h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (fun e => ne (bij.1 e))
      exact this.imp (hf _ _).1 (hf _ _).1
    · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ne
      exact (h a ha b hb (fun e => ne (e ▸ rfl))).imp (hf _ _).2 (hf _ _).2
  constructor
  · rintro ⟨c, m⟩
    refine ⟨(chain _).1 c, fun x hx => ?_⟩
    have : IsChain (· ≤ ·) (f '' insert x (s : Set (Fin n))) := by
      rw [chain]
      rintro a (rfl | ha) b (rfl | hb) ne
      · exact absurd rfl ne
      · exact hx b hb ne
      · exact (hx a ha ne.symm).symm
      · exact (chain _).1 c a ha b hb ne
    have e := m this (Set.image_mono (Set.subset_insert _ _))
    have : f x ∈ f '' (s : Set (Fin n)) := e ▸ Set.mem_image_of_mem f (Set.mem_insert _ _)
    exact Finset.mem_coe.1 ((bij.1.mem_set_image).1 this)
  · rintro ⟨c, m⟩
    refine ⟨(chain _).2 c, fun t ht sub => Set.Subset.antisymm sub fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := bij.2 y
    refine ⟨x, m x fun a ha ne => ?_, rfl⟩
    have := ht (sub ⟨a, ha, rfl⟩) hy (fun e => ne (bij.1 e).symm)
    exact (this.imp (hf _ _).1 (hf _ _).1).symm

lemma of_model {α : Type*} [LE α] {n : ℕ} (R : Fin n → Fin n → Prop) (f : Fin n → α)
    (bij : Function.Bijective f) (hf : ∀ i j, f i ≤ f j ↔ R i j) (C : Set α)
    (hC : IsMaxChain (· ≤ ·) C) : ∃ s : Finset (Fin n), MaxF R s ∧ C = f '' s ∧ C.ncard = s.card := by
  classical
  have e : C = f '' ((Finset.univ.filter fun i => f i ∈ C : Finset (Fin n)) : Set (Fin n)) := by
    ext y
    obtain ⟨x, rfl⟩ := bij.2 y
    rw [bij.1.mem_set_image]
    simp
  refine ⟨_, (maxF_iff R f bij hf _).1 (e ▸ hC), e, ?_⟩
  conv_lhs => rw [e]
  rw [Set.ncard_image_of_injective _ bij.1, Set.ncard_coe_finset]

/-- A finite group whose subgroups are listed by closed finite sets. -/
lemma model {G : Type*} [Group G] [Finite G] [DecidableEq G] {n : ℕ} (S : Fin n → Finset G)
    (closed : ∀ i, 1 ∈ S i ∧ ∀ a ∈ S i, ∀ b ∈ S i, a * b ∈ S i)
    (all : ∀ s : Finset G, 1 ∈ s → (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → ∃ i, S i = s)
    (inj : Function.Injective S) :
    ∃ f : Fin n → Subgroup G, Function.Bijective f ∧ (∀ i j, f i ≤ f j ↔ S i ⊆ S j) ∧
      ∀ i x, x ∈ f i ↔ x ∈ S i := by
  classical
  have inv : ∀ i, ∀ a ∈ S i, a⁻¹ ∈ S i := by
    intro i a ha
    have pow : ∀ k : ℕ, a ^ k ∈ S i := by
      intro k
      induction k with
      | zero => rw [pow_zero]; exact (closed i).1
      | succ k ih => rw [pow_succ]; exact (closed i).2 _ ih _ ha
    have : a⁻¹ = a ^ (orderOf a - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
    rw [this]; exact pow _
  let f : Fin n → Subgroup G := fun i =>
    { carrier := {x | x ∈ S i}
      one_mem' := (closed i).1
      mul_mem' := fun ha hb => (closed i).2 _ ha _ hb
      inv_mem' := fun ha => inv i _ ha }
  refine ⟨f, ⟨fun i j h => inj ?_, fun H => ?_⟩, fun i j => Iff.rfl, fun i x => Iff.rfl⟩
  · ext x
    exact SetLike.ext_iff.1 h x
  · have : Fintype G := Fintype.ofFinite G
    obtain ⟨i, hi⟩ := all (Finset.univ.filter (· ∈ H)) (by simp) (fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact mul_mem ha hb)
    refine ⟨i, ?_⟩
    ext x
    change x ∈ S i ↔ x ∈ H
    rw [hi]; simp

/-! ## Exercise 10 -/

open Equiv Equiv.Perm
open Arche.Lessons.CertFour.PermSmall.Shared (V VA card_VA)
open Arche.Drills.Claims.AlternatingFour (A4 card_a4)

abbrev S4 := Perm (Fin 4)
abbrev NS (G : Type*) [Group G] := ModularSubgroupLattices.normalSubgroups G

/-- A lattice of normal subgroups listed by an increasing chain. -/
lemma nsub_list {G : Type*} [Group G] {n : ℕ} (f : Fin n → Subgroup G) (mono : StrictMono f)
    (h : ∀ N : Subgroup G, N.Normal ↔ ∃ i, N = f i) :
    (∀ x y : NS G, x ≤ y ∨ y ≤ x) ∧ Nat.card (NS G) = n ∧
    (∀ C : Set (NS G), IsMaxChain (· ≤ ·) C ↔ C = Set.univ) := by
  have total : ∀ x y : NS G, x ≤ y ∨ y ≤ x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, rfl⟩ := (h x).1 hx
    obtain ⟨j, rfl⟩ := (h y).1 hy
    exact (le_total i j).imp (fun l => mono.monotone l) (fun l => mono.monotone l)
  have ch : IsChain (· ≤ ·) (Set.univ : Set (NS G)) := fun x _ y _ _ => total x y
  refine ⟨total, ?_, fun C => ⟨fun m => m.2 ch (Set.subset_univ _), ?_⟩⟩
  · let g : Fin n → NS G := fun i => ⟨f i, (h _).2 ⟨i, rfl⟩⟩
    have bij : Function.Bijective g := by
      refine ⟨fun i j e => mono.injective (congrArg Subtype.val e), ?_⟩
      rintro ⟨x, hx⟩
      obtain ⟨i, rfl⟩ := (h x).1 hx
      exact ⟨i, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro rfl
    exact ⟨ch, fun t _ sub => Set.Subset.antisymm sub (Set.subset_univ _)⟩

lemma s4_list :
    ∃ f : Fin 4 → Subgroup S4, f = ![⊥, V, alternatingGroup (Fin 4), ⊤] ∧ StrictMono f ∧
      ∀ N : Subgroup S4, N.Normal ↔ ∃ i, N = f i := by
  obtain ⟨h1, h2, h3⟩ := Arche.Lessons.CertFour.PermSmall.NormalS4.chainS
  refine ⟨_, rfl, Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun N => ?_⟩
  · fin_cases i
    · exact h1
    · exact h2
    · exact h3
  · rw [Arche.Lessons.CertFour.PermSmall.NormalS4.byClassSizes.1 N]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]

open Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups in
def fA : Fin 10 → Subgroup A4 := ![⊥, T 0, T 1, T 2, VA, P 0, P 1, P 2, P 3, ⊤]

def RA (i j : Fin 10) : Prop := i = 0 ∨ j = 9 ∨ i = j ∨ ((i = 1 ∨ i = 2 ∨ i = 3) ∧ j = 4)

instance : DecidableRel RA := fun i j => by unfold RA; infer_instance

set_option maxHeartbeats 2000000 in
open Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups in
lemma a4_model : Function.Bijective fA ∧ ∀ i j, fA i ≤ fA j ↔ RA i j := by
  have cards : ∀ i, Nat.card (fA i) = ![1, 2, 2, 2, 4, 3, 3, 3, 3, 12] i := by
    intro i
    fin_cases i
    exacts [card_bot, ct 0, ct 1, ct 2, card_VA, cp 0, cp 1, cp 2, cp 3, by
      change Nat.card (⊤ : Subgroup A4) = 12
      rw [card_top, card_a4]]
  have le : ∀ i j, RA i j → fA i ≤ fA j := by
    rintro i j (rfl | rfl | rfl | ⟨h | h | h, rfl⟩)
    · exact bot_le
    · exact le_top
    · exact le_rfl
    · subst h; exact (tv 0).le
    · subst h; exact (tv 1).le
    · subst h; exact (tv 2).le
  have inj : Function.Injective fA := by
    intro i j e
    have c : (![1, 2, 2, 2, 4, 3, 3, 3, 3, 12] : Fin 10 → ℕ) i = ![1, 2, 2, 2, 4, 3, 3, 3, 3, 12] j := by
      rw [← cards, ← cards, e]
    have tt : ∀ a b : Fin 3, T a = T b → a = b := fun a b h => injT h
    have pp : ∀ a b : Fin 4, P a = P b → a = b := fun a b h => injP h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd c (by decide)
      | exact absurd (tt _ _ e) (by decide)
      | exact absurd (pp _ _ e) (by decide)
  refine ⟨⟨inj, fun H => ?_⟩, fun i j => ⟨fun h => ?_, le i j⟩⟩
  · rcases casesA H with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨4, rfl⟩
    · fin_cases i
      exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    · fin_cases i
      exacts [⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩, ⟨8, rfl⟩]
  · rcases eq_or_lt_of_le h with e | lt
    · exact Or.inr (Or.inr (Or.inl (inj e)))
    rcases upper _ _ lt with e | e | ⟨e1, e2⟩
    · have : j = 9 := inj e
      exact Or.inr (Or.inl this)
    · have : i = 0 := inj e
      exact Or.inl this
    · have hj : j = 4 := inj e2
      rw [cards] at e1
      refine Or.inr (Or.inr (Or.inr ⟨?_, hj⟩))
      exact (show ∀ i : Fin 10, (![1, 2, 2, 2, 4, 3, 3, 3, 3, 12] : Fin 10 → ℕ) i = 2 →
        i = 1 ∨ i = 2 ∨ i = 3 by decide) i e1

lemma a4_lengths :
    (∀ C : Set (Subgroup A4), IsMaxChain (· ≤ ·) C → C.ncard = 3 ∨ C.ncard = 4) ∧
    (∃ C : Set (Subgroup A4), IsMaxChain (· ≤ ·) C ∧ C.ncard = 3) ∧
    (∃ C : Set (Subgroup A4), IsMaxChain (· ≤ ·) C ∧ C.ncard = 4) := by
  obtain ⟨bij, hf⟩ := a4_model
  have all : ∀ s : Finset (Fin 10), MaxF RA s → s.card = 3 ∨ s.card = 4 := by decide +kernel
  have two : MaxF RA {0, 5, 9} ∧ MaxF RA {0, 1, 4, 9} := by decide +kernel
  refine ⟨fun C hC => ?_, ⟨_, (maxF_iff RA fA bij hf _).2 two.1, ?_⟩,
    ⟨_, (maxF_iff RA fA bij hf _).2 two.2, ?_⟩⟩
  · obtain ⟨s, hs, -, e⟩ := of_model RA fA bij hf C hC
    rw [e]; exact all s hs
  · rw [Set.ncard_image_of_injective _ bij.1, Set.ncard_coe_finset]; rfl
  · rw [Set.ncard_image_of_injective _ bij.1, Set.ncard_coe_finset]; rfl

/-! ### `Q8` -/

abbrev Q8 := QuaternionGroup 2

open QuaternionGroup in
def SQ : Fin 6 → Finset Q8 :=
  ![{a 0}, {a 0, a 2}, {a 0, a 1, a 2, a 3}, {a 0, a 2, xa 0, xa 2}, {a 0, a 2, xa 1, xa 3},
    Finset.univ]

def RQ (i j : Fin 6) : Prop := i = 0 ∨ j = 5 ∨ i = j ∨ (i = 1 ∧ (j = 2 ∨ j = 3 ∨ j = 4))

instance : DecidableRel RQ := fun i j => by unfold RQ; infer_instance

open QuaternionGroup in
lemma q8_facts :
    ∃ f : Fin 6 → Subgroup Q8, Function.Bijective f ∧ (∀ i j, f i ≤ f j ↔ RQ i j) ∧
      f 0 = ⊥ ∧ f 1 = zpowers (a 2) ∧ f 2 = zpowers (a 1) ∧ f 3 = zpowers (xa 0) ∧
      f 4 = zpowers (xa 1) ∧ f 5 = ⊤ ∧ ∀ i, Nat.card (f i) = ![1, 2, 4, 4, 4, 8] i := by
  obtain ⟨f, bij, hle, mem⟩ := model (G := Q8) SQ
    (by decide +kernel) (by
      have : ∀ s : Finset Q8, 1 ∈ s → (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → ∃ i, SQ i = s := by
        decide +kernel
      exact this) (by decide +kernel)
  have zp : ∀ (i) (g : Q8), g ∈ SQ i → (∀ x ∈ SQ i, ∃ k : Fin 4, x = g ^ (k : ℕ)) →
      f i = zpowers g := by
    intro i g hg h
    refine le_antisymm (fun x hx => ?_) (zpowers_le.2 ((mem _ _).2 hg))
    obtain ⟨k, rfl⟩ := h x ((mem _ _).1 hx)
    exact pow_mem (mem_zpowers _) _
  refine ⟨f, bij, fun i j => ?_, ?_, zp 1 _ (by decide) (by decide), zp 2 _ (by decide) (by decide),
    zp 3 _ (by decide) (by decide), zp 4 _ (by decide) (by decide), ?_, fun i => ?_⟩
  · rw [hle]
    revert i j; decide +kernel
  · refine le_bot_iff.1 fun x hx => ?_
    have := (mem _ _).1 hx
    exact (show ∀ x : Q8, x ∈ SQ 0 → x = 1 by decide) x this
  · exact top_unique fun x _ => (mem _ _).2 (Finset.mem_univ x)
  · rw [card_of (f i) (SQ i) (mem i)]
    revert i; decide +kernel

/-! ### `C60` -/

def dv : Fin 12 → ℕ := ![1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]

def RC (i j : Fin 12) : Prop := dv i ∣ dv j

instance : DecidableRel RC := fun i j => by unfold RC; infer_instance

set_option maxRecDepth 100000 in
lemma c60_count :
    (∀ s : Finset (Fin 12), MaxF RC s → s.card = 5) ∧
    (Finset.univ.filter (MaxF RC)).card = 12 := by
  constructor <;> decide +kernel

open GroupProofs.Foundations.LatticeOfCyclicGroup in
lemma c60_chains (G : Type*) [Group G] [IsCyclic G] (hG : Nat.card G = 60) :
    (∀ C : Set (Subgroup G), IsMaxChain (· ≤ ·) C → C.ncard = 5) ∧
    {C : Set (Subgroup G) | IsMaxChain (· ≤ ·) C}.ncard = 12 := by
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨φ, -⟩ := CyclicSubgroupsAsDivisors.finite_by_orders gen hgen 60 (by norm_num) hG
  have d : ∀ i, dv i ∣ 60 := by decide
  let e : Fin 12 → DivisorsOf 60 := fun i => ⟨dv i, d i⟩
  have ebij : Function.Bijective e := by
    constructor
    · intro i j h
      exact (show ∀ i j, dv i = dv j → i = j by decide) i j (congrArg DivisorsOf.val h)
    · intro x
      have hx : x.val ∈ Nat.divisors 60 := Nat.mem_divisors.2 ⟨x.dvd, by norm_num⟩
      obtain ⟨i, hi⟩ := (show ∀ y ∈ Nat.divisors 60, ∃ i, dv i = y by decide) _ hx
      exact ⟨i, DivisorsOf.ext hi⟩
  let f : Fin 12 → Subgroup G := fun i => φ (e i)
  have bij : Function.Bijective f := φ.bijective.comp ebij
  have hf : ∀ i j, f i ≤ f j ↔ RC i j := fun i j => by
    change φ (e i) ≤ φ (e j) ↔ _
    rw [φ.le_iff_le]
    exact Iff.rfl
  have len : ∀ C : Set (Subgroup G), IsMaxChain (· ≤ ·) C → C.ncard = 5 := by
    intro C hC
    obtain ⟨s, hs, -, h⟩ := of_model RC f bij hf C hC
    rw [h]; exact c60_count.1 s hs
  refine ⟨len, ?_⟩
  have img : {C : Set (Subgroup G) | IsMaxChain (· ≤ ·) C} =
      (fun s : Finset (Fin 12) => f '' s) '' (Finset.univ.filter (MaxF RC) : Set (Finset (Fin 12))) := by
    ext C
    constructor
    · intro hC
      obtain ⟨s, hs, h, -⟩ := of_model RC f bij hf C hC
      exact ⟨s, by simpa using hs, h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact (maxF_iff RC f bij hf s).2 (by simpa using hs)
  rw [img, Set.ncard_image_of_injective, Set.ncard_coe_finset, c60_count.2]
  intro s t h
  exact Finset.coe_injective (bij.1.image_injective h)

/-- The divisors of `n` as a lattice, matched with the subgroups of a cyclic group of order `n`. -/
lemma cyclic_distributive (G : Type*) [Group G] [IsCyclic G] (n : ℕ) (hn : 1 ≤ n)
    (hG : Nat.card G = n) : DistributiveLattices.Distributive (Subgroup G) := by
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨φ, -⟩ := CyclicSubgroupsAsDivisors.finite_by_orders gen hgen n hn hG
  let ψ : DistributiveLattices.divisorLattice n ≃o GroupProofs.Foundations.LatticeOfCyclicGroup.DivisorsOf n :=
    { toFun := fun d => ⟨d.1, d.2⟩
      invFun := fun d => ⟨d.val, d.dvd⟩
      left_inv := fun d => rfl
      right_inv := fun d => rfl
      map_rel_iff' := Iff.rfl }
  let θ := ψ.trans φ
  intro x y z
  have h := DistributiveLattices.sublattice_distributive DistributiveLattices.divNat_distributive
    (DistributiveLattices.divisorLattice n) (θ.symm x) (θ.symm y) (θ.symm z)
  have := congrArg θ h
  simpa only [OrderIso.map_inf, OrderIso.map_sup, OrderIso.apply_symm_apply] using this

lemma isModularLattice_of {L : Type*} [Lattice L] (h : ModularSubgroupLattices.IsModular L) :
    IsModularLattice L :=
  ⟨fun {x} y {z} hxz => (h x y z hxz).ge⟩

/-- x.grp.order.modular-lattice.10.solution -/
theorem ex10 :
    -- (a)
    ((∀ N : Subgroup S4, N.Normal ↔ N = ⊥ ∨ N = V ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤) ∧
      (⊥ < V ∧ V < alternatingGroup (Fin 4) ∧ alternatingGroup (Fin 4) < ⊤) ∧
      (∀ C : Set (NS S4), IsMaxChain (· ≤ ·) C ↔ C = Set.univ) ∧
      (Set.univ : Set (NS S4)).ncard = 3 + 1) ∧
    -- (b)
    (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 60 →
      (∀ C : Set (Subgroup G), IsMaxChain (· ≤ ·) C → C.ncard = 4 + 1) ∧
      {C : Set (Subgroup G) | IsMaxChain (· ≤ ·) C}.ncard = 12) ∧
    -- (c)
    (∀ C : Set (Subgroup Q8), IsMaxChain (· ≤ ·) C ↔
      ∃ X ∈ ({zpowers (QuaternionGroup.a 1), zpowers (QuaternionGroup.xa 0),
          zpowers (QuaternionGroup.xa 1)} : Set (Subgroup Q8)),
        C = {⊥, zpowers (QuaternionGroup.a 2), X, ⊤}) ∧
    ((∀ C : Set (Subgroup Q8), IsMaxChain (· ≤ ·) C → C.ncard = 3 + 1) ∧
      {C : Set (Subgroup Q8) | IsMaxChain (· ≤ ·) C}.ncard = 3) ∧
    -- (d)
    ((∀ C : Set (Subgroup A4), IsMaxChain (· ≤ ·) C → C.ncard = 2 + 1 ∨ C.ncard = 3 + 1) ∧
      (∃ C : Set (Subgroup A4), IsMaxChain (· ≤ ·) C ∧ C.ncard = 2 + 1) ∧
      (∃ C : Set (Subgroup A4), IsMaxChain (· ≤ ·) C ∧ C.ncard = 3 + 1)) ∧
    -- which are modular
    (ModularSubgroupLattices.IsModular (NS S4) ∧
      (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 60 →
        DistributiveLattices.Distributive (Subgroup G) ∧
        ModularSubgroupLattices.IsModular (Subgroup G)) ∧
      ModularSubgroupLattices.IsModular (Subgroup Q8) ∧
      ¬ ModularSubgroupLattices.IsModular (Subgroup A4)) := by
  obtain ⟨f, fe, mono, hn⟩ := s4_list
  obtain ⟨-, card, maxc⟩ := nsub_list f mono hn
  obtain ⟨g, bij, hg, g0, g1, g2, g3, g4, g5, -⟩ := q8_facts
  have q8all : ∀ s : Finset (Fin 6), MaxF RQ s ↔ s = {0, 1, 2, 5} ∨ s = {0, 1, 3, 5} ∨ s = {0, 1, 4, 5} := by
    decide +kernel
  have img : ∀ k : Fin 6, g '' ({0, 1, k, 5} : Finset (Fin 6)) =
      {⊥, zpowers (QuaternionGroup.a 2), g k, ⊤} := by
    intro k
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      g0, g1, g5]
  have qc : ∀ C : Set (Subgroup Q8), IsMaxChain (· ≤ ·) C ↔
      ∃ X ∈ ({zpowers (QuaternionGroup.a 1), zpowers (QuaternionGroup.xa 0),
          zpowers (QuaternionGroup.xa 1)} : Set (Subgroup Q8)),
        C = {⊥, zpowers (QuaternionGroup.a 2), X, ⊤} := by
    intro C
    constructor
    · intro hC
      obtain ⟨s, hs, e, -⟩ := of_model RQ g bij hg C hC
      rcases (q8all s).1 hs with rfl | rfl | rfl
      · exact ⟨g 2, by rw [g2]; simp, by rw [e, img]⟩
      · exact ⟨g 3, by rw [g3]; simp, by rw [e, img]⟩
      · exact ⟨g 4, by rw [g4]; simp, by rw [e, img]⟩
    · rintro ⟨X, hX, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl
      · rw [← g2, ← img]; exact (maxF_iff RQ g bij hg _).2 ((q8all _).2 (Or.inl rfl))
      · rw [← g3, ← img]; exact (maxF_iff RQ g bij hg _).2 ((q8all _).2 (Or.inr (Or.inl rfl)))
      · rw [← g4, ← img]; exact (maxF_iff RQ g bij hg _).2 ((q8all _).2 (Or.inr (Or.inr rfl)))
  have qlen : ∀ C : Set (Subgroup Q8), IsMaxChain (· ≤ ·) C → C.ncard = 4 := by
    intro C hC
    obtain ⟨s, hs, -, e⟩ := of_model RQ g bij hg C hC
    rw [e]
    rcases (q8all s).1 hs with rfl | rfl | rfl <;> rfl
  have qcount : {C : Set (Subgroup Q8) | IsMaxChain (· ≤ ·) C}.ncard = 3 := by
    have : {C : Set (Subgroup Q8) | IsMaxChain (· ≤ ·) C} =
        (fun s : Finset (Fin 6) => g '' s) '' {{0, 1, 2, 5}, {0, 1, 3, 5}, {0, 1, 4, 5}} := by
      ext C
      constructor
      · intro hC
        obtain ⟨s, hs, e, -⟩ := of_model RQ g bij hg C hC
        exact ⟨s, (q8all s).1 hs, e.symm⟩
      · rintro ⟨s, hs, rfl⟩
        exact (maxF_iff RQ g bij hg s).2 ((q8all s).2 hs)
    rw [this, Set.ncard_image_of_injective]
    · rw [Set.ncard_insert_of_notMem (by simp [Finset.ext_iff]; decide),
        Set.ncard_pair (by decide)]
    · intro s t h
      exact Finset.coe_injective (bij.1.image_injective h)
  have modS : ModularSubgroupLattices.IsModular (NS S4) := ModularSubgroupLattices.normal_modular _
  refine ⟨⟨Arche.Lessons.CertFour.PermSmall.NormalS4.byClassSizes.1,
      Arche.Lessons.CertFour.PermSmall.NormalS4.chainS, maxc, by rw [Set.ncard_univ, card]⟩,
    fun G _ _ h => c60_chains G h, qc, ⟨qlen, qcount⟩, a4_lengths, modS, ?_, ?_, ?_⟩
  · intro G _ _ h
    have D := cyclic_distributive G 60 (by norm_num) h
    let _ : CommGroup G := IsCyclic.commGroup
    exact ⟨D, ModularSubgroupLattices.all_modular_of_normal fun H => inferInstance⟩
  · exact ModularSubgroupLattices.all_modular_of_normal ModularSubgroupLattices.quaternion_normal
  · intro h
    have := isModularLattice_of h
    obtain ⟨-, ⟨C, hC, c3⟩, ⟨D, hD, c4⟩⟩ := a4_lengths
    have conv : ∀ C : Set (Subgroup A4), IsMaxChain (· ≤ ·) C →
        ModularChainLengths.IsMaximalChain ⊥ ⊤ C := fun C hC =>
      ⟨fun x _ => ⟨bot_le, le_top⟩, hC.1, fun D _ hD sub => (hC.2 hD sub).symm⟩
    have := (ModularChainLengths.same_length_by_diamonds (⊥ : Subgroup A4) ⊤ bot_le).2.2.1 C D
      (conv C hC) (conv D hD) (Set.toFinite _) (Set.toFinite _)
    omega

/-! ## Exercise 11 -/

/-- A chief series is a chain of covers in the lattice of normal subgroups. -/
lemma chief_maximal {G : Type*} [Group G] {k : ℕ} (N : Fin (k + 1) → Subgroup G)
    (hn : ∀ i, (N i).Normal) (h0 : N 0 = ⊥) (h1 : N (Fin.last k) = ⊤)
    (lt : ∀ i : Fin k, N i.castSucc < N i.succ)
    (none : ∀ i : Fin k, ∀ M : Subgroup G, M.Normal → N i.castSucc < M → ¬ M < N i.succ)
    (b t : NS G) (hb : (b : Subgroup G) = ⊥) (ht : (t : Subgroup G) = ⊤) :
    ∃ x : Fin (k + 1) → NS G, StrictMono x ∧ (∀ i, (x i : Subgroup G) = N i) ∧
      ModularChainLengths.IsMaximalChain b t (Set.range x) := by
  let x : Fin (k + 1) → NS G := fun i => ⟨N i, hn i⟩
  have mono : StrictMono x := Fin.strictMono_iff_lt_succ.2 fun i => lt i
  have hx0 : x 0 = b := Subtype.ext (h0.trans hb.symm)
  have hx1 : x (Fin.last k) = t := Subtype.ext (h1.trans ht.symm)
  refine ⟨x, mono, fun _ => rfl, (ModularChainLengths.maximal_iff_covers x mono hx0 hx1).2 fun i => ?_⟩
  refine ⟨mono i.castSucc_lt_succ, fun M hM1 hM2 => ?_⟩
  exact none i M.1 M.2 hM1 hM2

/-- The product formula for two subgroups of a commutative group. -/
lemma card_sup_inf {G : Type*} [CommGroup G] [Finite G] (H K : Subgroup G) :
    Nat.card (H ⊔ K : Subgroup G) * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K := by
  have e := Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient H K).toEquiv
  have a := card_eq_card_quotient_mul_card_subgroup (K.subgroupOf H)
  have b := card_eq_card_quotient_mul_card_subgroup (K.subgroupOf (H ⊔ K))
  have c : Nat.card (K.subgroupOf H) = Nat.card (H ⊓ K : Subgroup G) := by
    rw [← inf_subgroupOf_left]
    exact Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
  have d : Nat.card (K.subgroupOf (H ⊔ K)) = Nat.card K :=
    Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv
  rw [c] at a
  rw [d] at b
  rw [b, a, ← e]
  ring

lemma cover_card {P : Type*} [CommGroup P] [Finite P] (p : ℕ) [Fact p.Prime] (hP : IsPGroup p P)
    (K H : Subgroup P) (h : K ⋖ H) : Nat.card H = p * Nat.card K := by
  let N := K.subgroupOf H
  have eK : Nat.card N = Nat.card K := Nat.card_congr (subgroupOfEquivOfLe h.le).toEquiv
  have c := card_eq_card_quotient_mul_card_subgroup N
  rw [eK] at c
  have pq : IsPGroup p (H ⧸ N) := (hP.to_subgroup H).to_quotient N
  have nt : Nontrivial (H ⧸ N) := by
    obtain ⟨x, hx, nx⟩ := SetLike.exists_of_lt h.lt
    refine ⟨⟨QuotientGroup.mk (⟨x, hx⟩ : H), 1, fun e => ?_⟩⟩
    rw [QuotientGroup.eq_one_iff] at e
    exact nx e
  have pdvd : p ∣ Nat.card (H ⧸ N) := by
    obtain ⟨m, hm, e⟩ := (pq.nontrivial_iff_card).1 nt
    rw [e]; exact dvd_pow_self p hm.ne'
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p pdvd
  let M : Subgroup H := (zpowers y).comap (QuotientGroup.mk' N)
  have NM : N ≤ M := fun x hx => by
    change (QuotientGroup.mk' N) x ∈ zpowers y
    rw [show (QuotientGroup.mk' N) x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
    exact one_mem _
  have KM : K ≤ M.map H.subtype := fun x hx =>
    ⟨⟨x, h.le hx⟩, NM hx, rfl⟩
  have MH : M.map H.subtype ≤ H := map_subtype_le M
  have ne : M.map H.subtype ≠ K := by
    intro e
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N y
    have : (z : P) ∈ M.map H.subtype := ⟨z, mem_zpowers _, rfl⟩
    rw [e] at this
    have z1 : (QuotientGroup.mk' N) z = 1 := (QuotientGroup.eq_one_iff z).2 this
    rw [z1, orderOf_one] at hy
    exact (Fact.out : p.Prime).one_lt.ne hy
  have eq : M.map H.subtype = H := (h.eq_or_eq KM MH).resolve_left ne
  have top : zpowers y = ⊤ := by
    refine top_unique fun q _ => ?_
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N q
    have : (z : P) ∈ M.map H.subtype := by rw [eq]; exact z.2
    obtain ⟨w, hw, e⟩ := this
    have : w = z := Subtype.ext e
    exact this ▸ hw
  have : Nat.card (H ⧸ N) = p := by
    rw [← card_top, ← top, Nat.card_zpowers, hy]
  rw [c, this]

lemma path_card {P : Type*} [CommGroup P] [Finite P] (p : ℕ) [Fact p.Prime] (hP : IsPGroup p P)
    {A B : Subgroup P} {n : ℕ} (h : ModularChainLengths.Path A B n) :
    Nat.card B = p ^ n * Nat.card A := by
  induction h with
  | nil a => simp
  | cons h _ ih => rw [ih, cover_card p hP _ _ h, pow_succ, mul_assoc]

/-- x.grp.order.modular-lattice.11.solution -/
theorem ex11 :
    -- (a)
    (∀ (G : Type*) [Group G] [Finite G] (k l : ℕ) (N : Fin (k + 1) → Subgroup G)
      (M : Fin (l + 1) → Subgroup G),
      (∀ i, (N i).Normal) → N 0 = ⊥ → N (Fin.last k) = ⊤ → (∀ i : Fin k, N i.castSucc < N i.succ) →
      (∀ i : Fin k, ∀ X : Subgroup G, X.Normal → N i.castSucc < X → ¬ X < N i.succ) →
      (∀ i, (M i).Normal) → M 0 = ⊥ → M (Fin.last l) = ⊤ → (∀ i : Fin l, M i.castSucc < M i.succ) →
      (∀ i : Fin l, ∀ X : Subgroup G, X.Normal → M i.castSucc < X → ¬ X < M i.succ) →
      k = l) ∧
    -- (b)
    (∀ (P : Type*) [CommGroup P] [Finite P] (p : ℕ) [Fact p.Prime], IsPGroup p P →
      (∀ H : Subgroup P, ∃ C : Set (Subgroup P), ModularChainLengths.IsMaximalChain ⊥ H C) ∧
      (∀ (H : Subgroup P) (C : Set (Subgroup P)), ModularChainLengths.IsMaximalChain ⊥ H C →
        Nat.card H = p ^ (C.ncard - 1) ∧ 0 < C.ncard) ∧
      (∀ H K : Subgroup P,
        ((H ⊔ K : Subgroup P) : Set P) = (H : Set P) * K ∧
        (∀ a b c d : ℕ, Nat.card H = p ^ a → Nat.card K = p ^ b →
          Nat.card (H ⊓ K : Subgroup P) = p ^ c → Nat.card (H ⊔ K : Subgroup P) = p ^ d →
          a + b = c + d) ∧
        Nat.card H * Nat.card K =
          Nat.card (H ⊓ K : Subgroup P) * Nat.card (H ⊔ K : Subgroup P))) := by
  constructor
  · intro G _ _ k l N M n1 n2 n3 n4 n5 m1 m2 m3 m4 m5
    have mod := isModularLattice_of (ModularSubgroupLattices.normal_modular G)
    let b : NS G := ⟨⊥, (inferInstance : (⊥ : Subgroup G).Normal)⟩
    let t : NS G := ⟨⊤, (inferInstance : (⊤ : Subgroup G).Normal)⟩
    have bt : b ≤ t := (bot_le : (⊥ : Subgroup G) ≤ ⊤)
    obtain ⟨x, mx, -, cx⟩ := chief_maximal N n1 n2 n3 n4 n5 b t rfl rfl
    obtain ⟨y, my, -, cy⟩ := chief_maximal M m1 m2 m3 m4 m5 b t rfl rfl
    exact (ModularChainLengths.same_length_by_diamonds b t bt).2.2.2 k l x y mx my cx cy
  · intro P _ _ p _ hP
    refine ⟨fun H => ?_, fun H C hC => ?_, fun H K => ⟨mul_normal H K, ?_, ?_⟩⟩
    · let S : Set (Set (Subgroup P)) := {C | C ⊆ Set.Icc ⊥ H ∧ IsChain (· ≤ ·) C}
      have fin : S.Finite := Set.toFinite _
      obtain ⟨C, hC⟩ := fin.exists_maximal ⟨∅, Set.empty_subset _, Set.pairwise_empty _⟩
      refine ⟨C, hC.1.1, hC.1.2, fun D hD chD sub => ?_⟩
      exact Set.Subset.antisymm (hC.2 ⟨hD, chD⟩ sub) sub
    · obtain ⟨path, pos⟩ := ModularChainLengths.IsMaximalChain.path_ncard (bot_le : ⊥ ≤ H) hC
        (Set.toFinite _)
      refine ⟨?_, pos⟩
      rw [path_card p hP path, card_bot, mul_one]
    · intro a b c d ha hb hc hd
      have e := card_sup_inf H K
      rw [ha, hb, hc, hd, ← pow_add, ← pow_add] at e
      have := Nat.pow_right_injective (Fact.out : p.Prime).two_le e
      omega
    · rw [← card_sup_inf H K, mul_comm]

/-! ## Exercise 12 -/

open DiamondCriterion (M3 N5 Contains)

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

def va : V4 := Multiplicative.ofAdd (1, 0)
def vb : V4 := Multiplicative.ofAdd (0, 1)

instance : DecidableLE M3 := fun x y =>
  inferInstanceAs (Decidable (DiamondCriterion.M3.le x y = true))

def SV : M3 → Finset V4
  | .zero => {1}
  | .p => {1, va}
  | .q => {1, vb}
  | .r => {1, va * vb}
  | .one => Finset.univ

set_option synthInstance.maxSize 2000 in
lemma v4_iso : ∃ e : M3 ≃o Subgroup V4, e .zero = ⊥ ∧ e .p = zpowers va ∧ e .q = zpowers vb ∧
    e .r = zpowers (va * vb) ∧ e .one = ⊤ := by
  let toF : Fin 5 ≃ M3 :=
    { toFun := ![.zero, .p, .q, .r, .one]
      invFun := fun x => match x with
        | .zero => 0 | .p => 1 | .q => 2 | .r => 3 | .one => 4
      left_inv := by decide
      right_inv := fun x => by cases x <;> rfl }
  obtain ⟨f, bij, hle, mem⟩ := model (G := V4) (fun i => SV (toF i))
    (by decide +kernel) (by
      have : ∀ s : Finset V4, 1 ∈ s → (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → ∃ i, SV (toF i) = s := by
        decide +kernel
      exact this) (by decide +kernel)
  have le : ∀ x y : M3, x ≤ y ↔ SV x ⊆ SV y := by
    intro x y
    change DiamondCriterion.M3.le x y = true ↔ _
    cases x <;> cases y <;> decide
  let e : M3 ≃o Subgroup V4 :=
    { toEquiv := toF.symm.trans (Equiv.ofBijective f bij)
      map_rel_iff' := by
        intro x y
        change f (toF.symm x) ≤ f (toF.symm y) ↔ x ≤ y
        rw [hle, le, toF.apply_symm_apply, toF.apply_symm_apply] }
  have val : ∀ (x : M3) (g : V4), g ∈ e x ↔ g ∈ SV x := by
    intro x g
    change g ∈ f (toF.symm x) ↔ _
    rw [mem, toF.apply_symm_apply]
  have zp : ∀ (x : M3) (g : V4), g * g = 1 → SV x = {1, g} → e x = zpowers g := by
    intro x g hg h
    ext y
    rw [val, h, mem_zp2 hg]; simp
  refine ⟨e, ?_, zp _ _ (by decide) rfl, zp _ _ (by decide) rfl, zp _ _ (by decide) rfl, ?_⟩
  · refine le_bot_iff.1 fun x hx => ?_
    rw [val] at hx
    exact Finset.mem_singleton.1 hx
  · exact top_unique fun x _ => (val _ _).2 (Finset.mem_univ x)

lemma cyclic_complemented (G : Type*) [Group G] [IsCyclic G] [Finite G] (n : ℕ)
    (hG : Nat.card G = n) :
    (∀ H : Subgroup G, ∃ K : Subgroup G, H ⊓ K = ⊥ ∧ H ⊔ K = ⊤) ↔ Squarefree n := by
  let _ : CommGroup G := IsCyclic.commGroup
  have hn : 1 ≤ n := hG ▸ Nat.card_pos
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨φ, hφ⟩ := CyclicSubgroupsAsDivisors.finite_by_orders gen hgen n hn hG
  have sub : ∀ d, d ∣ n → ∃ H : Subgroup G, Nat.card H = d := fun d hd =>
    ⟨φ ⟨d, hd⟩, (hφ ⟨d, hd⟩).2.1⟩
  have uniq : ∀ H K : Subgroup G, Nat.card H = Nat.card K → H = K := by
    intro H K h
    have hd : Nat.card K ∣ n := hG ▸ card_subgroup_dvd_card K
    exact ((hφ ⟨_, hd⟩).2.2 H h).trans ((hφ ⟨_, hd⟩).2.2 K rfl).symm
  constructor
  · intro comp
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have pn : p ∣ n := (dvd_mul_right p p).trans hpp
    obtain ⟨H, hH⟩ := sub p pn
    obtain ⟨K, i, s⟩ := comp H
    have e := card_sup_inf H K
    rw [i, s, card_bot, card_top, mul_one, hG, hH] at e
    have pK : p ∣ Nat.card K := by
      rw [e] at hpp
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hpp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p pK
    have : zpowers (y : G) = H := uniq _ _ (by rw [Nat.card_zpowers, orderOf_coe, hy, hH])
    have le : H ≤ K := this ▸ zpowers_le.2 y.2
    rw [inf_eq_left.2 le] at i
    rw [i, card_bot] at hH
    exact hp.one_lt.ne hH
  · intro sq H
    have hd : Nat.card H ∣ n := hG ▸ card_subgroup_dvd_card H
    obtain ⟨K, hK⟩ := sub (n / Nat.card H) (Nat.div_dvd_of_dvd hd)
    have mul : Nat.card H * Nat.card K = n := by rw [hK, Nat.mul_div_cancel' hd]
    have cop : Nat.Coprime (Nat.card H) (Nat.card K) :=
      Nat.coprime_of_squarefree_mul (mul.symm ▸ sq)
    have i : Nat.card (H ⊓ K : Subgroup G) = 1 := by
      have a := card_dvd_of_le (inf_le_left : H ⊓ K ≤ H)
      have b := card_dvd_of_le (inf_le_right : H ⊓ K ≤ K)
      exact Nat.eq_one_of_dvd_coprimes cop a b
    refine ⟨K, eq_bot_of_card_eq _ i, eq_top_of_card_eq _ ?_⟩
    have e := card_sup_inf H K
    rw [i, mul_one, mul] at e
    rw [e, hG]

lemma divisor_complemented (n : ℕ) (hn : 1 ≤ n) :
    (∀ d, d ∣ n → ∃ e, e ∣ n ∧ Nat.gcd d e = 1 ∧ Nat.lcm d e = n) ↔ Squarefree n := by
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have pn : p ∣ n := (dvd_mul_right p p).trans hpp
    obtain ⟨e, -, g, l⟩ := h p pn
    have m := Nat.gcd_mul_lcm p e
    rw [g, l, one_mul] at m
    rw [m] at hpp
    have : p ∣ e := Nat.dvd_of_mul_dvd_mul_left hp.pos hpp
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (g ▸ Nat.dvd_gcd dvd_rfl this))
  · intro sq d hd
    have m : d * (n / d) = n := Nat.mul_div_cancel' hd
    have cop : Nat.Coprime d (n / d) := Nat.coprime_of_squarefree_mul (m.symm ▸ sq)
    exact ⟨n / d, Nat.div_dvd_of_dvd hd, cop, by rw [cop.lcm_eq_mul, m]⟩

/-- x.grp.order.modular-lattice.12.solution -/
theorem ex12 :
    -- (a)
    ((∀ y : M3, (M3.p ⊓ y = .zero ∧ M3.p ⊔ y = .one) ↔ y = .q ∨ y = .r) ∧
      (∀ y : M3, (M3.q ⊓ y = .zero ∧ M3.q ⊔ y = .one) ↔ y = .p ∨ y = .r) ∧
      (∀ y : M3, (M3.r ⊓ y = .zero ∧ M3.r ⊔ y = .one) ↔ y = .p ∨ y = .q) ∧
      Nonempty (M3 ≃o Subgroup V4) ∧
      (∀ K : Subgroup V4, (zpowers va ⊓ K = ⊥ ∧ zpowers va ⊔ K = ⊤) ↔
        K = zpowers vb ∨ K = zpowers (va * vb)) ∧
      zpowers vb ≠ zpowers (va * vb) ∧
      (∀ K ∈ ({zpowers vb, zpowers (va * vb)} : Set (Subgroup V4)),
        (zpowers va : Set V4) * (K : Set V4) = Set.univ ∧ zpowers va ⊓ K = ⊥) ∧
      (∀ (L : Type) [Lattice L] [BoundedOrder L], DistributiveLattices.Distributive L →
        ∀ x y y' : L, x ⊓ y = ⊥ → x ⊔ y = ⊤ → x ⊓ y' = ⊥ → x ⊔ y' = ⊤ → y = y') ∧
      ModularSubgroupLattices.IsModular M3) ∧
    -- (b)
    (∀ (G : Type*) [Group G] [IsCyclic G] [Finite G] (n : ℕ), Nat.card G = n →
      ((∀ H : Subgroup G, ∃ K : Subgroup G, H ⊓ K = ⊥ ∧ H ⊔ K = ⊤) ↔ Squarefree n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((∀ d, d ∣ n → ∃ e, e ∣ n ∧ Nat.gcd d e = 1 ∧ Nat.lcm d e = n) ↔ Squarefree n)) := by
  have cp : ∀ y : M3, (M3.p ⊓ y = .zero ∧ M3.p ⊔ y = .one) ↔ y = .q ∨ y = .r := by
    intro y; cases y <;> decide
  refine ⟨⟨cp, fun y => by cases y <;> decide, fun y => by cases y <;> decide, ?_⟩,
    fun G _ _ _ n h => cyclic_complemented G n h, divisor_complemented⟩
  obtain ⟨e, e0, ep, eq, er, e1⟩ := v4_iso
  have comp : ∀ K : Subgroup V4, (zpowers va ⊓ K = ⊥ ∧ zpowers va ⊔ K = ⊤) ↔
      K = zpowers vb ∨ K = zpowers (va * vb) := by
    intro K
    obtain ⟨y, rfl⟩ := e.surjective K
    rw [← ep, ← eq, ← er, ← e0, ← e1, ← e.map_inf, ← e.map_sup]
    simp only [e.injective.eq_iff]
    exact cp y
  refine ⟨⟨e⟩, comp, ?_, ?_, ?_, ?_⟩
  · rw [← eq, ← er]; exact fun h => absurd (e.injective h) (by decide)
  · intro K hK
    have hK' : K = zpowers vb ∨ K = zpowers (va * vb) := by simpa using hK
    obtain ⟨i, s⟩ := (comp K).2 hK'
    refine ⟨?_, i⟩
    rw [← mul_normal, s, coe_top]
  · intro L _ _ D x y y' a b c d
    exact DistributiveLattices.complement_unique D ⟨a, b⟩ ⟨c, d⟩
  · unfold ModularSubgroupLattices.IsModular
    intro x y z
    cases x <;> cases y <;> cases z <;> decide

/-! ## Exercise 13 -/

def Median (L : Type*) [Lattice L] : Prop :=
  ∀ x y z : L, (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x) = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)

lemma median_of_distributive {L : Type*} [Lattice L] (D : DistributiveLattices.Distributive L) :
    Median L := by
  intro x y z
  have D' := DistributiveLattices.dual_of_distributive D
  have a : (x ⊔ y) ⊓ (y ⊔ z) = y ⊔ (x ⊓ z) := by rw [D' y x z, sup_comm x y]
  have b : (x ⊓ z) ⊓ (z ⊔ x) = x ⊓ z := inf_eq_left.2 (inf_le_left.trans le_sup_right)
  rw [a, inf_comm (y ⊔ (x ⊓ z)), D (z ⊔ x) y (x ⊓ z), inf_comm (z ⊔ x) y, D y z x,
    inf_comm (z ⊔ x), b, inf_comm y x, sup_comm (y ⊓ z), inf_comm z x]

lemma modular_of_median {L : Type*} [Lattice L] (m : Median L) :
    ModularSubgroupLattices.IsModular L := by
  intro x y z h
  have e := m x y z
  rw [inf_eq_right.2 h, sup_eq_left.2 h, sup_right_comm, sup_eq_right.2 (inf_le_left : x ⊓ y ≤ x),
    inf_assoc, inf_eq_right.2 (le_sup_of_le_right (le_refl z) : z ≤ y ⊔ z)] at e
  exact e

lemma median_sub (L : Type*) [Lattice L] (m : Median L) (S : Sublattice L) : Median S :=
  fun x y z => Subtype.ext (m x y z)

lemma median_not_M3 : ¬ Median M3 := fun m => absurd (m .p .q .r) (by decide)

lemma distributive_of_median (L : Type*) [Lattice L] (m : Median L) :
    DistributiveLattices.Distributive L := by
  intro x y z
  by_contra bad
  have mod : DiamondCriterion.Modular L := modular_of_median m
  obtain ⟨-, S, -, ⟨e⟩⟩ := (DiamondCriterion.pentagon_diamond_criterion L).2 mod x y z bad
    _ _ rfl rfl
  apply median_not_M3
  intro a b c
  have h := congrArg e (median_sub L m S (e.symm a) (e.symm b) (e.symm c))
  simpa only [OrderIso.map_inf, OrderIso.map_sup, OrderIso.apply_symm_apply] using h

/-- x.grp.order.modular-lattice.13.solution -/
theorem ex13 :
    (∀ (L : Type*) [Lattice L], DistributiveLattices.Distributive L → Median L) ∧
    (∀ (L : Type*) [Lattice L], Median L → ModularSubgroupLattices.IsModular L) ∧
    (∀ (L : Type*) [Lattice L], Median L → DistributiveLattices.Distributive L) ∧
    (∀ (L : Type*) [Lattice L], DistributiveLattices.Distributive L ↔ Median L) ∧
    (∀ (L : Type*) [Lattice L], Median L → ∀ S : Sublattice L, Median S) ∧
    ((M3.p ⊓ M3.q) ⊔ (M3.q ⊓ M3.r) ⊔ (M3.r ⊓ M3.p) = .zero ∧
      (M3.p ⊔ M3.q) ⊓ (M3.q ⊔ M3.r) ⊓ (M3.r ⊔ M3.p) = .one ∧ ¬ Median M3) ∧
    (∀ (L : Type*) [LinearOrder L] (x y z : L), x ≤ y → y ≤ z →
      (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x) = y) := by
  refine ⟨fun L _ D => median_of_distributive D, fun L _ m => modular_of_median m,
    fun L _ m => distributive_of_median L m,
    fun L _ => ⟨median_of_distributive, distributive_of_median L⟩, fun L _ m S => median_sub L m S,
    ⟨by decide, by decide, median_not_M3⟩,
    fun L _ x y z a b => ?_⟩
  rw [inf_eq_left.2 a, inf_eq_left.2 b, inf_eq_right.2 (a.trans b), sup_eq_right.2 a,
    sup_eq_left.2 a]

/-! ## Exercise 14 -/

abbrev S3 := Perm (Fin 3)

lemma s3_normal (N : Subgroup S3) :
    N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
  constructor
  · intro hN
    have odd : ∀ g ∈ N, sign g = -1 → N = ⊤ := by
      intro g hg s
      refine top_unique fun x _ => ?_
      have key : ∀ g : S3, sign g = -1 → ∀ x : S3, x = 1 ∨ x = g ∨
          ∃ a b : S3, x = (a * g * a⁻¹) * (b * g * b⁻¹) ∨ x = a * g * a⁻¹ := by decide +kernel
      rcases key g s x with rfl | rfl | ⟨a, b, rfl | rfl⟩
      · exact one_mem _
      · exact hg
      · exact mul_mem (hN.conj_mem _ hg _) (hN.conj_mem _ hg _)
      · exact hN.conj_mem _ hg _
    by_cases h1 : N = ⊥
    · exact Or.inl h1
    obtain ⟨⟨g, hg⟩, ne'⟩ := N.ne_bot_iff_exists_ne_one.1 h1
    have ne : g ≠ 1 := fun e => ne' (Subtype.ext e)
    right
    by_cases h2 : ∃ g ∈ N, sign g = -1
    · obtain ⟨g', hg', s⟩ := h2
      exact Or.inr (odd g' hg' s)
    have even : ∀ x ∈ N, sign x = 1 := fun x hx =>
      (Int.units_eq_one_or (sign x)).resolve_right fun s => h2 ⟨x, hx, s⟩
    refine Or.inl (le_antisymm (fun x hx => mem_alternatingGroup.2 (even x hx)) fun x hx => ?_)
    have key : ∀ g x : S3, g ≠ 1 → sign g = 1 → sign x = 1 → x = 1 ∨ x = g ∨ x = g⁻¹ := by
      decide +kernel
    rcases key g x ne (even g hg) (mem_alternatingGroup.1 hx) with rfl | rfl | rfl
    · exact one_mem _
    · exact hg
    · exact inv_mem hg
  · rintro (rfl | rfl | rfl) <;> infer_instance

lemma s3_chain : (⊥ : Subgroup S3) < alternatingGroup (Fin 3) ∧ alternatingGroup (Fin 3) < ⊤ := by
  constructor
  · refine bot_lt_iff_ne_bot.2 fun h => ?_
    have : (finRotate 3) ∈ alternatingGroup (Fin 3) := mem_alternatingGroup.2 (by decide)
    rw [h, mem_bot] at this
    exact absurd this (by decide)
  · refine lt_top_iff_ne_top.2 fun h => ?_
    have : (swap 0 1 : S3) ∈ alternatingGroup (Fin 3) := h ▸ mem_top _
    exact absurd (mem_alternatingGroup.1 this) (by decide)

lemma distributive_of_total {L : Type*} [Lattice L] (h : ∀ x y : L, x ≤ y ∨ y ≤ x) :
    DistributiveLattices.Distributive L := DistributiveLattices.total_distributive h

/-- A quotient `C_p × C_p` gives a diamond of normal subgroups. -/
lemma quotient_diamond {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal]
    (e : G ⧸ N ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) :
    (∀ M : Subgroup G, N ≤ M → M.Normal) ∧
    Contains M3 (NS G) ∧ ¬ DistributiveLattices.Distributive (NS G) := by
  let φ : G →* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
    e.toMonoidHom.comp (QuotientGroup.mk' N)
  have surj : Function.Surjective φ := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have ker : φ.ker = N := by
    ext x
    change e (QuotientGroup.mk x) = 1 ↔ x ∈ N
    rw [e.map_eq_one_iff, QuotientGroup.eq_one_iff]
  have normal : ∀ M : Subgroup G, N ≤ M → M.Normal := by
    intro M hM
    have : (M.map φ).comap φ = M := comap_map_eq_self (ker.symm ▸ hM)
    rw [← this]
    infer_instance
  let g : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  have gen : ∀ x : Multiplicative (ZMod p), ∃ k : ℤ, g ^ k = x := by
    intro x
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    refine ⟨k, ?_⟩
    change Multiplicative.ofAdd (k • (1 : ZMod p)) = x
    rw [zsmul_eq_mul, mul_one, hk]; rfl
  have g1 : g ≠ 1 := fun h => one_ne_zero (α := ZMod p) (Multiplicative.ofAdd.injective h)
  let A : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := (MonoidHom.snd _ _).ker
  let B : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := (MonoidHom.fst _ _).ker
  let C : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
    (MonoidHom.fst _ _).eqLocus (MonoidHom.snd _ _)
  have mA : ∀ x, x ∈ A ↔ x.2 = 1 := fun x => Iff.rfl
  have mB : ∀ x, x ∈ B ↔ x.1 = 1 := fun x => Iff.rfl
  have mC : ∀ x, x ∈ C ↔ x.1 = x.2 := fun x => Iff.rfl
  have ab : A ⊓ B = ⊥ := le_bot_iff.1 fun x hx =>
    Prod.ext ((mB x).1 hx.2) ((mA x).1 hx.1)
  have ac : A ⊓ C = ⊥ := le_bot_iff.1 fun x hx => by
    have a := (mA x).1 hx.1
    exact Prod.ext (((mC x).1 hx.2).trans a) a
  have bc : B ⊓ C = ⊥ := le_bot_iff.1 fun x hx => by
    have b := (mB x).1 hx.1
    exact Prod.ext b (((mC x).1 hx.2).symm.trans b)
  have sAB : A ⊔ B = ⊤ := top_unique fun x _ => by
    have : x = (x.1, 1) * (1, x.2) := by ext <;> simp
    rw [this]
    exact mul_mem (Subgroup.mem_sup_left ((mA _).2 rfl)) (Subgroup.mem_sup_right ((mB _).2 rfl))
  have sAC : A ⊔ C = ⊤ := top_unique fun x _ => by
    have : x = (x.1 * x.2⁻¹, 1) * (x.2, x.2) := by ext <;> simp
    rw [this]
    exact mul_mem (Subgroup.mem_sup_left ((mA _).2 rfl)) (Subgroup.mem_sup_right ((mC _).2 rfl))
  have sBC : B ⊔ C = ⊤ := top_unique fun x _ => by
    have : x = (1, x.2 * x.1⁻¹) * (x.1, x.1) := by ext <;> simp
    rw [this]
    exact mul_mem (Subgroup.mem_sup_left ((mB _).2 rfl)) (Subgroup.mem_sup_right ((mC _).2 rfl))
  have nbot : ∀ X : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)),
      ∀ x ∈ X, x ≠ 1 → X ≠ ⊥ := fun X x hx ne h => ne (by rwa [h, mem_bot] at hx)
  have An : A ≠ ⊥ := nbot A (g, 1) ((mA _).2 rfl) fun h => g1 (congrArg Prod.fst h)
  have Bn : B ≠ ⊥ := nbot B (1, g) ((mB _).2 rfl) fun h => g1 (congrArg Prod.snd h)
  have Cn : C ≠ ⊥ := nbot C (g, g) ((mC _).2 rfl) fun h => g1 (congrArg Prod.fst h)
  have At : A ≠ ⊤ := fun h => g1 ((mA (1, g)).1 (h ▸ mem_top _))
  have Bt : B ≠ ⊤ := fun h => g1 ((mB (g, 1)).1 (h ▸ mem_top _))
  have Ct : C ≠ ⊤ := fun h => g1 ((mC (g, 1)).1 (h ▸ mem_top _))
  -- pull the diamond back to `G`
  let c : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)) → NS G := fun X =>
    ⟨X.comap φ, normal _ (ker ▸ fun x hx => by
      change φ x ∈ X
      rw [MonoidHom.mem_ker.1 hx]; exact one_mem _)⟩
  have cinj : Function.Injective c := fun X Y h =>
    comap_injective surj (congrArg Subtype.val h)
  have csup : ∀ X Y, c X ⊔ c Y = c (X ⊔ Y) := fun X Y =>
    Subtype.ext (comap_sup_eq _ _ _ surj)
  have cinf : ∀ X Y, c X ⊓ c Y = c (X ⊓ Y) := fun X Y => Subtype.ext (comap_inf X Y φ).symm
  let h : M3 → NS G := fun x => match x with
    | .zero => c ⊥ | .p => c A | .q => c B | .r => c C | .one => c ⊤
  have vals : Function.Injective h := by
    have nodup : [(⊥ : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))), A, B, C, ⊤].Nodup := by
      have AB : A ≠ B := fun q => An (by rw [← ab, ← q, inf_idem])
      have AC : A ≠ C := fun q => An (by rw [← ac, ← q, inf_idem])
      have BC : B ≠ C := fun q => Bn (by rw [← bc, ← q, inf_idem])
      have bt : (⊥ : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))) ≠ ⊤ := by
        intro q
        exact At (top_unique (q ▸ bot_le))
      simp [An.symm, Bn.symm, Cn.symm, At, Bt, Ct, AB, AC, BC, bt]
    have inj := List.nodup_iff_injective_get.1 nodup
    let idx : M3 → Fin 5 := fun x => match x with
      | .zero => 0 | .p => 1 | .q => 2 | .r => 3 | .one => 4
    have hh : ∀ x, h x = c ([(⊥ : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))), A, B, C, ⊤].get (idx x)) := by
      intro x; cases x <;> rfl
    intro x y q
    rw [hh, hh] at q
    have := inj (cinj q)
    exact (show ∀ x y : M3, idx x = idx y → x = y by
      intro x y; cases x <;> cases y <;> decide) x y this
  have ca : c ⊥ ≤ c A ∧ c ⊥ ≤ c B ∧ c ⊥ ≤ c C ∧ c A ≤ c ⊤ ∧ c B ≤ c ⊤ ∧ c C ≤ c ⊤ :=
    ⟨comap_mono bot_le, comap_mono bot_le, comap_mono bot_le, comap_mono le_top,
      comap_mono le_top, comap_mono le_top⟩
  have msup : ∀ x y, h (x ⊔ y) = h x ⊔ h y := by
    intro x y
    cases x <;> cases y <;>
      first
        | exact (sup_idem _).symm
        | (change _ = c _ ⊔ c _
           rw [csup]
           simp only [sup_comm B A, sup_comm C A, sup_comm C B, sAB, sAC, sBC, bot_sup_eq,
             sup_bot_eq, top_sup_eq, sup_top_eq]
           rfl)
  have minf : ∀ x y, h (x ⊓ y) = h x ⊓ h y := by
    intro x y
    cases x <;> cases y <;>
      first
        | exact (inf_idem _).symm
        | (change _ = c _ ⊓ c _
           rw [cinf]
           simp only [inf_comm B A, inf_comm C A, inf_comm C B, ab, ac, bc, bot_inf_eq,
             inf_bot_eq, top_inf_eq, inf_top_eq]
           rfl)
  let H : LatticeHom M3 (NS G) := ⟨⟨h, msup⟩, minf⟩
  have M : Contains M3 (NS G) := by
    let S : Sublattice (NS G) :=
      { carrier := Set.range H
        supClosed' := by
          rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
          exact ⟨x ⊔ y, msup x y⟩
        infClosed' := by
          rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
          exact ⟨x ⊓ y, minf x y⟩ }
    let i : M3 ≃ S := Equiv.ofInjective h vals
    refine ⟨S, ⟨(OrderIso.symm
      { toEquiv := i
        map_rel_iff' := fun {x y} => ?_ })⟩⟩
    change h x ≤ h y ↔ x ≤ y
    rw [← sup_eq_right, ← msup, vals.eq_iff, sup_eq_right]
  refine ⟨normal, M, fun D => ?_⟩
  have d := D (c A) (c B) (c C)
  rw [csup, cinf, cinf, cinf, csup, sBC, inf_top_eq, ab, ac, sup_bot_eq] at d
  exact An (cinj d)

def d4Hom : D4 →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun x := match x with
    | r i => (Multiplicative.ofAdd (i.val : ZMod 2), 1)
    | sr i => (Multiplicative.ofAdd (i.val : ZMod 2), Multiplicative.ofAdd 1)
  map_one' := by decide
  map_mul' := by decide

open QuaternionGroup in
def q8Hom : Q8 →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun x := match x with
    | a i => (Multiplicative.ofAdd (i.val : ZMod 2), 1)
    | xa i => (Multiplicative.ofAdd (i.val : ZMod 2), Multiplicative.ofAdd 1)
  map_one' := by decide
  map_mul' := by decide

lemma not_distributive_of_hom {G : Type*} [Group G]
    (f : G →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (hf : Function.Surjective f)
    (Z : Subgroup G) (hZ : f.ker = Z) :
    Contains M3 (NS G) ∧ ¬ DistributiveLattices.Distributive (NS G) := by
  subst hZ
  exact (quotient_diamond 2 f.ker (QuotientGroup.quotientKerEquivOfSurjective f hf)).2

/-- x.grp.order.modular-lattice.14.solution -/
theorem ex14 :
    -- (a), the chains
    ((∀ N : Subgroup S3, N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤) ∧
      ((⊥ : Subgroup S3) < alternatingGroup (Fin 3) ∧ alternatingGroup (Fin 3) < ⊤) ∧
      (∀ N : Subgroup A4, N.Normal ↔ N = ⊥ ∨ N = VA ∨ N = ⊤) ∧ (⊥ < VA ∧ VA < ⊤) ∧
      (∀ N : Subgroup S4, N.Normal ↔ N = ⊥ ∨ N = V ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤) ∧
      (⊥ < V ∧ V < alternatingGroup (Fin 4) ∧ alternatingGroup (Fin 4) < ⊤)) ∧
    -- (a), the answers
    (DistributiveLattices.Distributive (NS S3) ∧ DistributiveLattices.Distributive (NS A4) ∧
      DistributiveLattices.Distributive (NS S4) ∧
      (Contains M3 (NS V4) ∧ ¬ DistributiveLattices.Distributive (NS V4)) ∧
      (Contains M3 (NS Q8) ∧ ¬ DistributiveLattices.Distributive (NS Q8)) ∧
      (Contains M3 (NS D4) ∧ ¬ DistributiveLattices.Distributive (NS D4))) ∧
    -- the quotients used
    (Nonempty (V4 ⧸ (⊥ : Subgroup V4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      q8Hom.ker = center Q8 ∧ Function.Surjective q8Hom ∧
      d4Hom.ker = center D4 ∧ Function.Surjective d4Hom) ∧
    -- (b)
    (∀ (G : Type*) [Group G] (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal],
      (G ⧸ N ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) →
      (∀ M : Subgroup G, N ≤ M → M.Normal) ∧
      Contains M3 (NS G) ∧ ¬ DistributiveLattices.Distributive (NS G)) := by
  have a4n := Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups.byLattice
  have s4n := Arche.Lessons.CertFour.PermSmall.NormalS4.byClassSizes.1
  have a4c := Arche.Lessons.CertFour.PermSmall.NormalS4.chainA
  have d3 : DistributiveLattices.Distributive (NS S3) := by
    have mono : StrictMono ![(⊥ : Subgroup S3), alternatingGroup (Fin 3), ⊤] :=
      Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i
        · exact s3_chain.1
        · exact s3_chain.2
    refine distributive_of_total (nsub_list _ mono fun N => ?_).1
    rw [s3_normal]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have dA : DistributiveLattices.Distributive (NS A4) := by
    have mono : StrictMono ![(⊥ : Subgroup A4), VA, ⊤] :=
      Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i
        · exact a4c.1
        · exact a4c.2
    refine distributive_of_total (nsub_list _ mono fun N => ?_).1
    rw [a4n]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have d4' : DistributiveLattices.Distributive (NS S4) := by
    obtain ⟨f, -, mono, hn⟩ := s4_list
    exact distributive_of_total (nsub_list f mono hn).1
  have v4e : V4 ⧸ (⊥ : Subgroup V4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    QuotientGroup.quotientBot.trans (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2))
  have qs : Function.Surjective q8Hom := by unfold Function.Surjective; decide
  have ds : Function.Surjective d4Hom := by unfold Function.Surjective; decide
  have qk : q8Hom.ker = center Q8 := by
    ext x
    rw [MonoidHom.mem_ker, mem_center_iff]
    revert x; decide
  have dk : d4Hom.ker = center D4 := by
    ext x
    rw [MonoidHom.mem_ker, mem_center_iff]
    revert x; decide
  exact ⟨⟨s3_normal, s3_chain, a4n, a4c, s4n, Arche.Lessons.CertFour.PermSmall.NormalS4.chainS⟩,
    ⟨d3, dA, d4', (quotient_diamond 2 (⊥ : Subgroup V4) v4e).2,
      not_distributive_of_hom q8Hom qs _ qk, not_distributive_of_hom d4Hom ds _ dk⟩,
    ⟨⟨v4e⟩, qk, qs, dk, ds⟩,
    fun G _ p _ N _ e => quotient_diamond p N e⟩

end Arche.Lessons.Sol.L2.B23
