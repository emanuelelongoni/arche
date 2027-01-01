import Arche.Developments.SylowExistenceFullPowerSubgroup.Check04
import Arche.Drills.Items.CutAndDivide
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.sylow.existence.full-power-subgroup`. The points `1, …, n` of
the drills are `0, …, n - 1` here. `g • S` is `gS`, `stabilizer G S` is the subgroup of all `g` with `gS = S`, and
`orbit G S` is the set of all `gS`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.FullPower

open Equiv MulAction
open scoped Pointwise

/-! ### Subgroups that do not exist -/

/-- The even permutations of `1, 2, 3, 4`. -/
abbrev A4 := alternatingGroup (Fin 4)

/-- The even permutations of `1, 2, 3, 4, 5`. -/
abbrev A5 := alternatingGroup (Fin 5)

/-- The orders of the two groups. -/
theorem orders : Nat.card A4 = 12 ∧ Nat.card A5 = 60 := by
  constructor <;> rw [nat_card_alternatingGroup, Nat.card_fin] <;> rfl

/-- A subgroup of index `2` contains every element of odd order. The group may be infinite. -/
theorem odd_mem {G : Type*} [Group G] (H : Subgroup G) (hi : H.index = 2) (g : G) (h : Odd (orderOf g)) :
    g ∈ H := by
  obtain ⟨n, hn⟩ := h
  have e : g = (g ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, show (n + 1) * 2 = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  rw [e]
  exact H.sq_mem_of_index_two hi _

/-- So its order is at least the number of elements `g` with `gᵏ = e`, for an odd number `k`. -/
theorem odd_count {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) (hi : H.index = 2) (k : ℕ)
    (hk : Odd k) : (Finset.univ.filter fun g : G => g ^ k = 1).card ≤ Nat.card H := by
  rw [← Set.ncard_coe_finset, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
  refine Set.ncard_le_ncard (fun g hg => odd_mem H hi g ?_) (Set.toFinite _)
  exact hk.of_dvd_nat (orderOf_dvd_of_pow_eq_one (by simpa using hg))

/-- The even permutations of `1, 2, 3, 4` have no subgroup with six elements. -/
theorem no_six (H : Subgroup A4) : Nat.card H ≠ 6 := fun h => by
  have i := H.card_mul_index
  rw [h, orders.1] at i
  have a := odd_count H (by omega) 3 (by decide)
  have b : (Finset.univ.filter fun g : A4 => g ^ 3 = 1).card = 9 := by decide +kernel
  omega

/-- Every group of order `15` is cyclic. -/
theorem fifteen (G : Type*) [Group G] (h : Nat.card G = 15) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have norm : ∀ (p q : ℕ) [Fact p.Prime] (a : G), p * q = 15 → orderOf a = p → ¬ p ∣ q →
      (∀ n, n ∣ q → n % p = 1 % p → n = 1) → (Subgroup.zpowers a).Normal := by
    intro p q _ a pq o nd one
    have pos : 0 < p := (Fact.out : p.Prime).pos
    have c : Nat.card (Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, o]
    have i : (Subgroup.zpowers a).index = q := by
      have := (Subgroup.zpowers a).card_mul_index
      rw [c, h, ← pq] at this
      exact Nat.eq_of_mul_eq_mul_left pos this
    let P := (IsPGroup.of_card (p := p) (n := 1) (by rw [c, pow_one])).toSylow (by rwa [i])
    have s : Nat.card (Sylow p G) = 1 := one _ (i ▸ P.card_dvd_index) (card_sylow_modEq_one p G)
    have := (Nat.card_eq_one_iff_unique.1 s).1
    exact P.normal_of_subsingleton
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h]; norm_num)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [h]; norm_num)
  have na := norm 3 5 a rfl ha (by decide) fun n d m => by
    have := Nat.le_of_dvd (by decide) d
    interval_cases n <;> omega
  have nb := norm 5 3 b rfl hb (by decide) fun n d m => by
    have := Nat.le_of_dvd (by decide) d
    interval_cases n <;> omega
  have co : (orderOf a).Coprime (orderOf b) := by rw [ha, hb]; decide
  have dis : Disjoint (Subgroup.zpowers a) (Subgroup.zpowers b) := by
    refine Subgroup.disjoint_of_coprime_natCard ?_
    rwa [Nat.card_zpowers, Nat.card_zpowers]
  have comm : Commute a b := Subgroup.commute_of_normal_of_disjoint _ _ na nb dis a b
    (Subgroup.mem_zpowers a) (Subgroup.mem_zpowers b)
  refine isCyclic_of_card_le_orderOf (a * b) ?_
  rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime co, ha, hb, h]

/-! ### Is one element enough? -/

/-- Drill `dev.grp.sylow.existence.full-power-subgroup/eight-without-generator`. The permutations of `1, 2, 3, 4`
form a group of order `24`. The symmetries of a square, as permutations of its corners, are a subgroup with `8`
elements. Among all `24` permutations the orders are exactly `1`, `2`, `3` and `4`, so none has order `8`, and the general
statement is false. -/
theorem eight_without_generator :
    (Nat.card (Perm (Fin 4)) = 24 ∧ Nat.card CutAndDivide.square = 8 ∧
      (∀ n : ℕ, (∃ g : Perm (Fin 4), orderOf g = n) ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) ∧
      ¬ ∃ g : Perm (Fin 4), orderOf g = 8) ∧
    ¬ ∀ (G : Type) [Group G], Nat.card G = 24 → (∃ H : Subgroup G, Nat.card H = 8) → ∃ g : G, orderOf g = 8 := by
  have C : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have three : ∀ g : Perm (Fin 4), g ^ 3 = 1 ∨ g ^ 4 = 1 := by decide +kernel
  have all : ∀ n : ℕ, (∃ g : Perm (Fin 4), orderOf g = n) ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
    intro n
    constructor
    · rintro ⟨g, rfl⟩
      rcases three g with h | h
      · have := (Nat.dvd_prime Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one h)
        omega
      · have d := orderOf_dvd_of_pow_eq_one h
        have := Nat.le_of_dvd (by decide) d
        interval_cases orderOf g <;> omega
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, orderOf_one⟩
      · exact ⟨swap 0 1, orderOf_eq_prime (by decide) (by decide)⟩
      · exact ⟨swap 0 1 * swap 1 2, orderOf_eq_prime (by decide) (by decide)⟩
      · exact ⟨swap 0 1 * swap 1 2 * swap 2 3,
          orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)⟩
  have no : ¬ ∃ g : Perm (Fin 4), orderOf g = 8 := fun h => by
    have := (all 8).1 h
    omega
  exact ⟨⟨C, CutAndDivide.card_square, all, no⟩, fun h => no (h _ C ⟨_, CutAndDivide.card_square⟩)⟩

/-! ### What keeps a subset in its place -/

/-- The residues `g` modulo `12` with `g + S = S`. -/
def keep (S : Finset (ZMod 12)) : Finset (ZMod 12) := Finset.univ.filter fun g => S.image (g + ·) = S

/-- Drill `dev.grp.sylow.existence.full-power-subgroup/subsets-on-a-clock`. The numbers are `2`, `1`, `3`, `2`. The
elements that keep the set in place are, in the same order, `0, 6`; `0`; `0, 4, 8`; `0, 6`. In every group under
addition such an element lies in `S` if `0` does. In the integers modulo `12` the set `{0, 4, 8}` is a subgroup, `1` takes `{0, 1}` to `{1, 2}`,
and `6` exchanges `{0, 1}` with `{6, 7}`. -/
theorem subsets_on_a_clock :
    ((keep {0, 6}).card = 2 ∧ (keep {0, 1}).card = 1 ∧ (keep {0, 4, 8}).card = 3 ∧ (keep {0, 1, 6, 7}).card = 2) ∧
    (keep {0, 6} = {0, 6} ∧ keep {0, 1} = {0} ∧ keep {0, 4, 8} = {0, 4, 8} ∧ keep {0, 1, 6, 7} = {0, 6}) ∧
    (∀ (A : Type*) [AddGroup A] (S : Set A) (g : A), (0 : A) ∈ S → (g + ·) '' S = S → g ∈ S) ∧
    (∃ H : AddSubgroup (ZMod 12), (H : Set (ZMod 12)) = {0, 4, 8}) ∧
    ({0, 1} : Finset (ZMod 12)).image (1 + ·) = {1, 2} ∧
    ({0, 1} : Finset (ZMod 12)).image (6 + ·) = {6, 7} ∧
    ({6, 7} : Finset (ZMod 12)).image (6 + ·) = {0, 1} := by
  refine ⟨by decide +kernel, by decide +kernel, fun A _ S g h e => e ▸ ⟨0, h, add_zero g⟩,
    ⟨{ carrier := {0, 4, 8}, zero_mem' := by simp, add_mem' := ?_, neg_mem' := ?_ }, rfl⟩,
    by decide, by decide, by decide⟩
  · intro a b
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert a b
    decide
  · intro a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert a
    decide

/-! ### How large can it be? -/

/-- The set `{1, 3}` of residues modulo `4`; the group is written with a multiplication here. -/
def oneThree : Set (Multiplicative (ZMod 4)) := {.ofAdd 1, .ofAdd 3}

/-- Drill `dev.grp.sylow.existence.full-power-subgroup/as-large-as-the-set`. Let `S` be a finite subset, not
empty, of any group, and let the subgroup `H` of all `g` with `gS = S` have as many elements as `S`. Then `S = Hs`
for each `s` in `S`, and `S` is a subgroup exactly if it contains `e`. For the residues modulo `4` and `S = {1, 3}`
the subgroup `H` is `{0, 2}`, with two elements like `S`, and `S` does not contain `0` and is not a subgroup. So
the general statement is false. -/
theorem as_large_as_the_set :
    (∀ (G : Type*) [Group G] (S : Set G), S.Finite → S.Nonempty → Nat.card (stabilizer G S) = S.ncard →
      (∀ s ∈ S, S = {x | ∃ h ∈ stabilizer G S, x = h * s}) ∧
      ((∃ K : Subgroup G, (K : Set G) = S) ↔ 1 ∈ S)) ∧
    (oneThree.ncard = 2 ∧
      (stabilizer (Multiplicative (ZMod 4)) oneThree : Set (Multiplicative (ZMod 4))) = {.ofAdd 0, .ofAdd 2} ∧
      Nat.card (stabilizer (Multiplicative (ZMod 4)) oneThree) = 2 ∧ (1 : Multiplicative (ZMod 4)) ∉ oneThree ∧
      ¬ ∃ K : Subgroup (Multiplicative (ZMod 4)), (K : Set (Multiplicative (ZMod 4))) = oneThree) ∧
    ¬ ∀ (G : Type) [Group G] (S : Set G), S.Finite → S.Nonempty → Nat.card (stabilizer G S) = S.ncard →
      ∃ K : Subgroup G, (K : Set G) = S := by
  have two : oneThree.ncard = 2 := Set.ncard_pair (by decide)
  have st : (stabilizer (Multiplicative (ZMod 4)) oneThree : Set (Multiplicative (ZMod 4))) = {.ofAdd 0, .ofAdd 2} := by
    have e : oneThree = (({.ofAdd 1, .ofAdd 3} : Finset (Multiplicative (ZMod 4))) : Set _) := by
      simp [oneThree]
    ext g
    rw [SetLike.mem_coe, mem_stabilizer_iff, e, ← Finset.coe_smul_finset, Finset.coe_inj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    revert g
    decide +kernel
  have cst : Nat.card (stabilizer (Multiplicative (ZMod 4)) oneThree) = 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, st]
    exact Set.ncard_pair (by decide)
  have out : (1 : Multiplicative (ZMod 4)) ∉ oneThree := by
    simp only [oneThree, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have no : ¬ ∃ K : Subgroup (Multiplicative (ZMod 4)), (K : Set (Multiplicative (ZMod 4))) = oneThree :=
    fun ⟨K, hK⟩ => out (hK ▸ K.one_mem)
  refine ⟨fun G _ S fin _ h => ?_, ⟨two, st, cst, out, no⟩, fun h => no (h _ oneThree (Set.toFinite _)
    (Set.nonempty_of_ncard_ne_zero (by omega)) (by rw [cst, two]))⟩
  have coset : ∀ s ∈ S, S = {x | ∃ h ∈ stabilizer G S, x = h * s} := by
    intro s hs
    have e : {x | ∃ h ∈ stabilizer G S, x = h * s} = (· * s) '' (stabilizer G S : Set G) :=
      Set.ext fun x => ⟨fun ⟨h, a, b⟩ => ⟨h, a, b.symm⟩, fun ⟨h, a, b⟩ => ⟨h, a, b.symm⟩⟩
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ fin).symm
    · rintro x ⟨g, hg, rfl⟩
      exact (mem_stabilizer_iff.1 hg).subset ⟨s, hs, rfl⟩
    · rw [e, Set.ncard_image_of_injective _ (mul_left_injective s), ← h, ← Nat.card_coe_set_eq]
      rfl
  refine ⟨coset, fun ⟨K, hK⟩ => hK ▸ K.one_mem, fun one => ⟨stabilizer G S, ?_⟩⟩
  conv_rhs => rw [coset 1 one]
  ext x
  simp

/-! ### Put it together -/

/-- Drill `dev.grp.sylow.existence.full-power-subgroup/remainders-of-binomials`. The remainders are `1`, `2`, `2`,
`1`. The rule: for a prime `p` and all `n` and `m`, the number of ways to choose `pⁿ` of `pⁿm` things leaves the
same remainder as `m`. -/
theorem remainders_of_binomials :
    (Nat.choose 12 3 % 3 = 1 ∧ Nat.choose 18 9 % 3 = 2 ∧ Nat.choose 50 25 % 5 = 2 ∧ Nat.choose 28 4 % 2 = 1) ∧
    (∀ p n m : ℕ, p.Prime → Nat.choose (p ^ n * m) (p ^ n) % p = m % p) ∧
    (12 = 3 ^ 1 * 4 ∧ 4 % 3 = 1 ∧ 18 = 3 ^ 2 * 2 ∧ 9 = 3 ^ 2 ∧ 50 = 5 ^ 2 * 2 ∧ 25 = 5 ^ 2 ∧
      28 = 2 ^ 2 * 7 ∧ 4 = 2 ^ 2 ∧ 7 % 2 = 1) := by
  have key : ∀ p n m : ℕ, p.Prime → Nat.choose (p ^ n * m) (p ^ n) % p = m % p := by
    intro p n m hp
    have : Fact p.Prime := ⟨hp⟩
    have h : (p ^ n * m).choose (p ^ n * 1) ≡ m.choose 1 [MOD p] :=
      Choose.choose_pow_mul_pow_mul_modEq_choose_nat
    rwa [mul_one, Nat.choose_one_right] at h
  exact ⟨⟨key 3 1 4 Nat.prime_three, key 3 2 2 Nat.prime_three, key 5 2 2 Nat.prime_five,
    key 2 2 7 Nat.prime_two⟩, key, by norm_num⟩

/-- Drill `dev.grp.sylow.existence.full-power-subgroup/subsets-of-six`. The even permutations of `1, 2, 3, 4` are a
group of order `12` without a subgroup with six elements. So no subset is kept in its place by exactly six elements,
and the general statement is false. The number `6` is not a power of a prime, and the group has `924 = 12 · 77`
subsets with six elements. -/
theorem subsets_of_six :
    (Nat.card A4 = 12 ∧ (∀ H : Subgroup A4, Nat.card H ≠ 6) ∧
      ∀ S : Set A4, S.ncard = 6 → Nat.card (stabilizer A4 S) ≠ 6) ∧
    (¬ IsPrimePow 6 ∧ {S : Finset A4 | S.card = 6}.ncard = 924 ∧ 924 = 12 * 77) ∧
    ¬ ∀ (G : Type) [Group G], Nat.card G = 12 → ∃ S : Set G, S.ncard = 6 ∧ Nat.card (stabilizer G S) = 6 := by
  refine ⟨⟨orders.1, no_six, fun S _ => no_six _⟩, ⟨?_, ?_, rfl⟩, fun h => ?_⟩
  · rw [isPrimePow_nat_iff]
    rintro ⟨p, k, hp, hk, e⟩
    have a := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.prime_two.dvd_of_dvd_pow (e ▸ (by decide : 2 ∣ 6)))
    have b := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
      (Nat.prime_three.dvd_of_dvd_pow (e ▸ (by decide : 3 ∣ 6)))
    omega
  · have e : {S : Finset A4 | S.card = 6} = ((Finset.univ.powersetCard 6 : Finset (Finset A4)) : Set _) := by
      ext S; simp
    rw [e, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, ← Nat.card_eq_fintype_card, orders.1]
    rfl
  · obtain ⟨S, -, h⟩ := h A4 orders.1
    exact no_six _ h

/-! ### How many small orbits? -/

/-- The symmetries of a regular pentagon. -/
abbrev D5 := DihedralGroup 5

/-- The list of all `gS`. -/
def moved (S : Finset D5) : Finset (Finset D5) := Finset.univ.image fun g => S.image (g * ·)

/-- The list is the orbit. -/
theorem orbit_eq (S : Finset D5) : orbit D5 S = (moved S : Set (Finset D5)) := by
  ext T
  simp only [moved, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rfl

/-- The orbits with `d` members of the subsets with two elements. -/
def orbits (d : ℕ) : Set (Set (Finset D5)) := {O | (∃ S : Finset D5, S.card = 2 ∧ O = orbit D5 S) ∧ O.ncard = d}

/-- They can be counted in the lists. -/
theorem count_orbits (d : ℕ) : (orbits d).ncard =
    (((Finset.univ.powersetCard 2).image moved).filter fun o => o.card = d).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (Finset.coe_injective (α := Finset D5))]
  congr 1
  ext O
  simp only [orbits, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_image,
    Finset.mem_powersetCard_univ]
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, h⟩
    rw [orbit_eq, Set.ncard_coe_finset] at h
    exact ⟨_, ⟨⟨S, hS, rfl⟩, h⟩, (orbit_eq S).symm⟩
  · rintro ⟨_, ⟨⟨S, hS, rfl⟩, h⟩, rfl⟩
    exact ⟨⟨S, hS, (orbit_eq S).symm⟩, by rwa [Set.ncard_coe_finset]⟩

/-- The subsets with two elements that have a given property can be counted in a list. -/
theorem count_pairs (q : Finset D5 → Prop) [DecidablePred q] :
    {S : Finset D5 | S.card = 2 ∧ q S}.ncard = ((Finset.univ.powersetCard 2).filter q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext S
  simp

/-- The subgroup `{e, s}`, where `s² = e`. -/
def pair {G : Type*} [Group G] [DecidableEq G] (s : G) (b : s * s = 1) : Subgroup G where
  carrier := (({1, s} : Finset G) : Set G)
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at *
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [b]
  inv_mem' := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at *
    rcases hx with rfl | rfl
    · simp
    · exact .inr (inv_eq_of_mul_eq_one_left b)

/-- If a left coset of `K` is a subgroup, it is `K`. So different subgroups have different orbits. -/
theorem same_orbit {G : Type*} [Group G] (H K : Subgroup G) (h : orbit G (H : Set G) = orbit G (K : Set G)) :
    H = K := by
  obtain ⟨g, hg⟩ := orbit_eq_iff.1 h
  have hg : g • (K : Set G) = H := hg
  obtain ⟨k, hk, e⟩ : (1 : G) ∈ g • (K : Set G) := hg ▸ H.one_mem
  have m : g ∈ K := by
    rw [eq_inv_of_mul_eq_one_left (show g * k = 1 from e)]
    exact K.inv_mem hk
  exact SetLike.coe_injective (hg.symm.trans (smul_coe_set m))

/-- The subgroups of order `2` are the `{e, s}` with `s ≠ e` and `s² = e`. -/
theorem order_two {G : Type*} [Group G] [DecidableEq G] (H : Subgroup G) :
    Nat.card H = 2 ↔ ∃ s : G, s ≠ 1 ∧ s * s = 1 ∧ (H : Set G) = (({1, s} : Finset G) : Set G) := by
  constructor
  · intro h
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, Set.ncard_eq_two] at h
    obtain ⟨a, b, ne, e⟩ := h
    have key : ∀ s : G, s ≠ 1 → (H : Set G) = {1, s} →
        ∃ s : G, s ≠ 1 ∧ s * s = 1 ∧ (H : Set G) = (({1, s} : Finset G) : Set G) := by
      intro s hs e
      refine ⟨s, hs, ?_, by simpa using e⟩
      have m : s ∈ (H : Set G) := e ▸ (by simp)
      have : s * s ∈ (H : Set G) := H.mul_mem m m
      rw [e] at this
      rcases this with t | t
      · exact t
      · exact absurd (mul_eq_left.1 t) hs
    have one : (1 : G) ∈ (H : Set G) := H.one_mem
    rw [e] at one
    rcases one with rfl | o
    · exact key b ne.symm e
    · obtain rfl : (1 : G) = b := o
      exact key a ne (by rw [e, Set.pair_comm])
  · rintro ⟨s, hs, -, e⟩
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, e, Set.ncard_coe_finset, Finset.card_pair hs.symm]

/-- The pentagon has five subgroups of order `2`. -/
theorem five_subgroups : {H : Subgroup D5 | Nat.card H = 2}.ncard = 5 := by
  have e : (fun H : Subgroup D5 => (H : Set D5)) '' {H : Subgroup D5 | Nat.card H = 2} =
      (fun s : D5 => (({1, s} : Finset D5) : Set D5)) '' ({s | s ≠ 1 ∧ s * s = 1} : Set D5) := by
    ext T
    constructor
    · rintro ⟨H, h, rfl⟩
      obtain ⟨s, a, b, c⟩ := (order_two H).1 h
      exact ⟨s, ⟨a, b⟩, c.symm⟩
    · rintro ⟨s, ⟨a, b⟩, rfl⟩
      exact ⟨pair s b, (order_two _).2 ⟨s, a, b, rfl⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ (SetLike.coe_injective (A := Subgroup D5)), e, Set.InjOn.ncard_image]
  · have f : ({s | s ≠ 1 ∧ s * s = 1} : Set D5) =
        ((Finset.univ.filter fun s : D5 => s ≠ 1 ∧ s * s = 1) : Set D5) := by ext; simp
    rw [f, Set.ncard_coe_finset]
    decide +kernel
  · intro s hs t _ h
    have : ({1, s} : Finset D5) = {1, t} := Finset.coe_injective h
    have m : s ∈ ({1, t} : Finset D5) := this ▸ (by simp)
    simpa [hs.1] using m

/-- Drill `dev.grp.sylow.existence.full-power-subgroup/pairs-in-the-pentagon`. The pentagon has ten symmetries, five
subgroups of order `2` and `45` subsets with two elements. There are five orbits with five members, with `25` subsets
in them; the other `20` subsets form two orbits with ten members, and there are no orbits of other sizes. The
explanation: for each subgroup of order `2` the left cosets are an orbit with five members, every subset in an orbit
with five members is such a coset, different subgroups have different orbits, and the other subsets are kept in place
only by `e`. -/
theorem pairs_in_the_pentagon :
    (Nat.card D5 = 10 ∧ {H : Subgroup D5 | Nat.card H = 2}.ncard = 5 ∧ {S : Finset D5 | S.card = 2}.ncard = 45) ∧
    ((orbits 5).ncard = 5 ∧ {S : Finset D5 | S.card = 2 ∧ (orbit D5 S).ncard = 5}.ncard = 25 ∧
      {S : Finset D5 | S.card = 2 ∧ (orbit D5 S).ncard ≠ 5}.ncard = 20 ∧ (orbits 10).ncard = 2) ∧
    (∀ S : Finset D5, S.card = 2 → (orbit D5 S).ncard = 5 ∨ (orbit D5 S).ncard = 10) ∧
    (∀ H : Subgroup D5, Nat.card H = 2 → {T : Set D5 | ∃ g : D5, T = g • (H : Set D5)}.ncard = 5 ∧
      {T : Set D5 | ∃ g : D5, T = g • (H : Set D5)} = orbit D5 (H : Set D5)) ∧
    (∀ S : Finset D5, S.card = 2 → ((orbit D5 S).ncard = 5 ↔
      ∃ H : Subgroup D5, Nat.card H = 2 ∧ ∃ g : D5, (S : Set D5) = g • (H : Set D5))) ∧
    (∀ H K : Subgroup D5, orbit D5 (H : Set D5) = orbit D5 (K : Set D5) → H = K) ∧
    ∀ S : Finset D5, S.card = 2 → (orbit D5 S).ncard ≠ 5 → ∀ g : D5, g • S = S → g = 1 := by
  have size : ∀ S : Finset D5, (orbit D5 S).ncard = (moved S).card := fun S => by
    rw [orbit_eq, Set.ncard_coe_finset]
  have small : ∀ a b : D5, a ≠ b → ((moved {a, b}).card = 5 ∨ (moved {a, b}).card = 10) ∧
      ((moved {a, b}).card = 5 ↔ ∃ s : D5, s ≠ 1 ∧ s * s = 1 ∧ ∃ g : D5, {a, b} = ({1, s} : Finset D5).image (g * ·)) ∧
      ((moved {a, b}).card ≠ 5 → ∀ g : D5, ({a, b} : Finset D5).image (g * ·) = {a, b} → g = 1) := by
    decide +kernel
  have sets : ∀ (g : D5) (F : Finset D5), ((F.image (g * ·) : Finset D5) : Set D5) = g • (F : Set D5) := fun g F =>
    Finset.coe_image
  refine ⟨⟨by rw [Nat.card_eq_fintype_card]; rfl, five_subgroups, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun S h => ?_, fun H h => ?_,
    fun S h => ?_, same_orbit, fun S h n g e => ?_⟩
  · exact (by simpa using count_pairs fun _ => True : _ = (Fintype.card D5).choose 2).trans rfl
  · rw [count_orbits]; decide +kernel
  · simp only [size]; rw [count_pairs]; decide +kernel
  · simp only [size]; rw [count_pairs]; decide +kernel
  · rw [count_orbits]; decide +kernel
  · obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.1 h
    rw [size]; exact (small a b ne).1
  · have o : {T : Set D5 | ∃ g : D5, T = g • (H : Set D5)} = orbit D5 (H : Set D5) :=
      Set.ext fun T => ⟨fun ⟨g, e⟩ => ⟨g, e.symm⟩, fun ⟨g, e⟩ => ⟨g, e.symm⟩⟩
    refine ⟨?_, o⟩
    obtain ⟨s, hs, hq, e⟩ := (order_two H).1 h
    have l : {T : Set D5 | ∃ g : D5, T = g • (H : Set D5)} =
        (fun F : Finset D5 => (F : Set D5)) '' (moved {1, s} : Set (Finset D5)) := by
      ext T
      simp only [moved, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨_, ⟨g, rfl⟩, by rw [sets, e]⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, by rw [sets, e]⟩
    rw [l, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    exact (small 1 s hs.symm).2.1.2 ⟨s, hs, hq, 1, by simp⟩
  · obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.1 h
    rw [size, (small a b ne).2.1]
    constructor
    · rintro ⟨s, hs, hq, g, e⟩
      exact ⟨pair s hq, (order_two _).2 ⟨s, hs, hq, rfl⟩, g, by rw [e, sets]; rfl⟩
    · rintro ⟨H, hH, g, e⟩
      obtain ⟨s, hs, hq, f⟩ := (order_two H).1 hH
      exact ⟨s, hs, hq, g, Finset.coe_injective (by rw [e, sets, f])⟩
  · obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.1 h
    exact (small a b ne).2.2 (by rwa [size] at n) g e

/-! ### The number modulo the prime -/

/-- The number of subgroups whose order is the full power of `p` is the number of Sylow `p`-subgroups. -/
theorem number_eq {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (n : ℕ)
    (h : n = p ^ (Nat.card G).factorization p) : {K : Subgroup G | Nat.card K = n}.ncard = Nat.card (Sylow p G) := by
  have e : {K : Subgroup G | Nat.card K = n} = Set.range fun P : Sylow p G => (P : Subgroup G) :=
    Set.ext fun K => by rw [Set.mem_ofPred_eq, h, ← CutAndDivide.sylow_iff]; rfl
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ fun P Q => Sylow.ext, Set.ncard_univ]

/-- Drill `dev.grp.sylow.existence.full-power-subgroup/possible-numbers`. In every group of order `36` the number of
subgroups of order `9` leaves the remainder `1` modulo `3`. This excludes `2`, `3` and `6`, and not `1` and `4`. Both
of these occur: `1` in the cyclic group of order `36`, and `4` in the product of the even permutations of
`1, 2, 3, 4` and a group of order `3`. -/
theorem possible_numbers :
    (∀ (G : Type*) [Group G], Nat.card G = 36 →
      {K : Subgroup G | Nat.card K = 9}.ncard % 3 = 1 ∧ {K : Subgroup G | Nat.card K = 9}.ncard ≠ 2 ∧
      {K : Subgroup G | Nat.card K = 9}.ncard ≠ 3 ∧ {K : Subgroup G | Nat.card K = 9}.ncard ≠ 6) ∧
    (1 % 3 = 1 ∧ 2 % 3 ≠ 1 ∧ 3 % 3 ≠ 1 ∧ 4 % 3 = 1 ∧ 6 % 3 ≠ 1) ∧
    (IsCyclic (Multiplicative (ZMod 36)) ∧ Nat.card (Multiplicative (ZMod 36)) = 36 ∧
      {K : Subgroup (Multiplicative (ZMod 36)) | Nat.card K = 9}.ncard = 1) ∧
    (Nat.card (A4 × Multiplicative (ZMod 3)) = 36 ∧
      {K : Subgroup (A4 × Multiplicative (ZMod 3)) | Nat.card K = 9}.ncard = 4) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have fac : 9 = 3 ^ (36 : ℕ).factorization 3 := by
    have a := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) (n := 36) (by decide)).1 (by decide)
    have b := mt (Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) (n := 36) (by decide)).2 (by decide)
    rw [show (36 : ℕ).factorization 3 = 2 by omega]
    rfl
  have c36 : Nat.card (Multiplicative (ZMod 36)) = 36 := by simp
  have c3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
  have cp : Nat.card (A4 × Multiplicative (ZMod 3)) = 36 := by rw [Nat.card_prod, orders.1, c3]
  refine ⟨fun G _ h => ?_, by decide, ⟨inferInstance, c36, ?_⟩, cp, ?_⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have m : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
    rw [number_eq 3 9 (by rw [h]; exact fac)]
    exact ⟨m, by omega, by omega, by omega⟩
  · rw [number_eq 3 9 (by rw [c36]; exact fac)]
    exact CutAndDivide.one_of_normal default inferInstance
  · rw [number_eq 3 9 (by rw [cp]; exact fac), CutAndDivide.numbers_multiply,
      CutAndDivide.one_of_prime (G := Multiplicative (ZMod 3)) 3 (by rw [c3]; exact Nat.prime_three), mul_one]
    let g : A4 := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide)⟩
    have o : orderOf g = 3 := orderOf_eq_prime (by decide) (by decide)
    have c : Nat.card (Subgroup.zpowers g) = 3 ^ 1 := by rw [Nat.card_zpowers, o, pow_one]
    have i : (Subgroup.zpowers g).index = 4 := by
      have := (Subgroup.zpowers g).card_mul_index
      rw [c, orders.1] at this
      omega
    let P := (IsPGroup.of_card c).toSylow (by rw [i]; norm_num)
    have d : Nat.card (Sylow 3 A4) ∣ 4 := P.card_dvd_index.trans (dvd_of_eq i)
    have m : Nat.card (Sylow 3 A4) % 3 = 1 := card_sylow_modEq_one 3 _
    have ne : Nat.card (Sylow 3 A4) ≠ 1 := fun h => by
      have := (Nat.card_eq_one_iff_unique.1 h).1
      have n : (Subgroup.zpowers g).Normal := P.normal_of_subsingleton
      let t : A4 := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (n.conj_mem g (Subgroup.mem_zpowers g) t)
      have f : (g ^ k).1 3 = 3 := Perm.zpow_apply_eq_self_of_apply_eq_self (f := g.1) (by decide) k
      exact absurd (hk ▸ f) (by decide)
    have := Nat.le_of_dvd (by norm_num) d
    generalize Nat.card (Sylow 3 A4) = n at *
    interval_cases n <;> omega

/-! ### Which orders are sure? -/

/-- Drill `dev.grp.sylow.existence.full-power-subgroup/order-sixty`. Every group of order `60` has subgroups of order
`4`, `5` and `2`. The even permutations of `1, …, 5` are a group of order `60` without a subgroup of order `15` or
`30`. The reasons: a subgroup of index `2` is normal and contains all elements of odd order, and there are `44` of these
besides `e`; every group of order `15` is cyclic, and no permutation of five things has order `15`. -/
theorem order_sixty :
    (∀ (G : Type*) [Group G], Nat.card G = 60 → (∃ H : Subgroup G, Nat.card H = 4) ∧
      (∃ H : Subgroup G, Nat.card H = 5) ∧ ∃ H : Subgroup G, Nat.card H = 2) ∧
    (Nat.card A5 = 60 ∧ (∀ H : Subgroup A5, Nat.card H ≠ 15) ∧ ∀ H : Subgroup A5, Nat.card H ≠ 30) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index = 2 → H.Normal ∧ ∀ g : G, Odd (orderOf g) → g ∈ H) ∧
    {g : A5 | Odd (orderOf g) ∧ g ≠ 1}.ncard = 44 ∧
    (∀ (G : Type*) [Group G], Nat.card G = 15 → IsCyclic G) ∧ ∀ g : Perm (Fin 5), orderOf g ≠ 15 := by
  have no : ∀ g : Perm (Fin 5), orderOf g ≠ 15 := by
    have key : ∀ g : Perm (Fin 5), g ^ 15 = 1 → g ^ 3 = 1 ∨ g ^ 5 = 1 := by decide +kernel
    intro g h
    rcases key g (h ▸ pow_orderOf_eq_one g) with e | e <;>
    · have := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one e)
      omega
  have odd : (Finset.univ.filter fun g : A5 => g ^ 15 = 1).card = 45 := by decide +kernel
  refine ⟨fun G _ h => ?_, ⟨orders.2, fun H h => ?_, fun H h => ?_⟩, fun G _ H hi =>
    ⟨Subgroup.normal_of_index_eq_two hi, odd_mem H hi⟩, ?_, fifteen, no⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    refine ⟨?_, ?_, ?_⟩
    · exact Sylow.exists_subgroup_card_pow_prime 2 (n := 2) (by rw [h]; decide)
    · simpa using Sylow.exists_subgroup_card_pow_prime (G := G) 5 (n := 1) (by rw [h]; decide)
    · simpa using Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := 1) (by rw [h]; decide)
  · obtain ⟨g, hg⟩ := (fifteen H h).exists_ofOrder_eq_natCard
    refine no (g : A5).1 ?_
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hg, h]
  · have i := H.card_mul_index
    rw [h, orders.2] at i
    have := odd_count H (by omega) 15 (by decide)
    omega
  · have e : {g : A5 | Odd (orderOf g) ∧ g ≠ 1} =
        ((Finset.univ.filter fun g : A5 => g ^ 15 = 1 ∧ g ≠ 1) : Set A5) := by
      ext g
      have key : ∀ g : A5, g ^ 15 = 1 ∨ g ^ 2 = 1 := by decide +kernel
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
      refine and_congr_left fun ne => ⟨fun h => (key g).resolve_right fun e => ne ?_, fun h =>
        (by decide : Odd 15).of_dvd_nat (orderOf_dvd_of_pow_eq_one h)⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact absurd (orderOf_eq_prime e ne ▸ h) (by decide)
    rw [e, Set.ncard_coe_finset]
    decide +kernel

end Arche.Drills.Items.FullPower
