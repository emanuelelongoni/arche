import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.foundations.subgroup-tests.what-to-check`. The clock is
`ZMod 12`. Points `1, 2, 3` are `0, 1, 2`, and permutations are composed from right to left. A set "is a
subgroup" if it is the set of elements of a `Subgroup` (or `AddSubgroup`) of the group. -/

set_option autoImplicit false

namespace Arche.Drills.Items.WhatToCheck

/-! ### What comes with one element -/

/-- The set contains with any two of its elements, equal or not, also their sum. -/
def HasSums {A : Type*} [Add A] (S : Set A) : Prop := ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S

/-- The set contains with each of its elements also its negative. -/
def HasNegatives {A : Type*} [Neg A] (S : Set A) : Prop := ∀ a ∈ S, -a ∈ S

/-- A set with all sums contains `a, a + a, a + a + a, …` if it contains `a`. -/
theorem HasSums.multiple {A : Type*} [AddMonoid A] {S : Set A} (h : HasSums S) {a : A} (ha : a ∈ S)
    (n : ℕ) : (n + 1) • a ∈ S := by
  induction n with
  | zero => simpa using ha
  | succ n ih => rw [succ_nsmul]; exact h _ ih _ ha

/-- If `T` contains `a` and all sums, and consists of multiples of `a`, then it lies in every set of hours
that contains `a` and all sums, and so it has the least number of hours. -/
theorem least_with_sums (a : ZMod 12) (T : Finset (ZMod 12)) (ha : a ∈ T)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) (hm : ∀ t ∈ T, ∃ n : Fin 12, t = (n.val + 1) • a) :
    (∀ S : Set (ZMod 12), a ∈ S → HasSums S → (T : Set (ZMod 12)) ⊆ S) ∧
    IsLeast {n | ∃ S : Set (ZMod 12), a ∈ S ∧ HasSums S ∧ S.ncard = n} T.card := by
  have sub : ∀ S : Set (ZMod 12), a ∈ S → HasSums S → (T : Set (ZMod 12)) ⊆ S := by
    intro S hS h t ht
    obtain ⟨n, rfl⟩ := hm t ht
    exact h.multiple hS n
  refine ⟨sub, ⟨T, ha, hT, Set.ncard_coe_finset T⟩, ?_⟩
  rintro n ⟨S, hS, h, rfl⟩
  rw [← Set.ncard_coe_finset T]
  exact Set.ncard_le_ncard (sub S hS h) (Set.toFinite S)

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/hours-by-sums`. The least number of hours in
a set that contains the hour given and all sums is `3`, `4`, `6`, `12` for `8`, `9`, `10`, `7`. The hours
`a, a + a, …` are those of the explanation, in this order, with `0` last; for `7` they are all twelve.
After `0` the same hours come again. -/
theorem hours_by_sums :
    (IsLeast {n | ∃ S : Set (ZMod 12), 8 ∈ S ∧ HasSums S ∧ S.ncard = n} 3 ∧
      IsLeast {n | ∃ S : Set (ZMod 12), 9 ∈ S ∧ HasSums S ∧ S.ncard = n} 4 ∧
      IsLeast {n | ∃ S : Set (ZMod 12), 10 ∈ S ∧ HasSums S ∧ S.ncard = n} 6 ∧
      IsLeast {n | ∃ S : Set (ZMod 12), 7 ∈ S ∧ HasSums S ∧ S.ncard = n} 12) ∧
    ((List.range 3).map (fun n => (n + 1) • (8 : ZMod 12)) = [8, 4, 0] ∧
      (List.range 4).map (fun n => (n + 1) • (9 : ZMod 12)) = [9, 6, 3, 0] ∧
      (List.range 6).map (fun n => (n + 1) • (10 : ZMod 12)) = [10, 8, 6, 4, 2, 0] ∧
      (∀ x : ZMod 12, x ∈ (List.range 12).map (fun n => (n + 1) • (7 : ZMod 12))) ∧
      12 • (7 : ZMod 12) = 0 ∧ ∀ n < 12, 0 < n → n • (7 : ZMod 12) ≠ 0) ∧
    (∀ n : ℕ, (n + 3) • (8 : ZMod 12) = n • 8 ∧ (n + 4) • (9 : ZMod 12) = n • 9 ∧
      (n + 6) • (10 : ZMod 12) = n • 10 ∧ (n + 12) • (7 : ZMod 12) = n • 7) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by decide +kernel, fun n => ?_⟩
  · exact (least_with_sums 8 {8, 4, 0} (by decide) (by decide) (by decide +kernel)).2
  · exact (least_with_sums 9 {9, 6, 3, 0} (by decide) (by decide) (by decide +kernel)).2
  · exact (least_with_sums 10 {10, 8, 6, 4, 2, 0} (by decide) (by decide) (by decide +kernel)).2
  · exact (least_with_sums 7 Finset.univ (by decide) (by simp) (by decide +kernel)).2
  · simp only [add_nsmul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact add_eq_left.2 (by decide +kernel)

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/sums-but-no-negatives`. The positive integers
and the integers from `10` on contain all sums, but not all negatives; they contain no negative number at
all, and two integers from `10` on have a sum of at least `20`. The even integers and `{0}` contain all sums
and all negatives. The odd integers contain all negatives, but not the sum `1 + 1`. -/
theorem sums_but_no_negatives :
    ((HasSums {n : ℤ | 0 < n} ∧ ¬ HasNegatives {n : ℤ | 0 < n}) ∧
      ¬ (HasSums {n : ℤ | Even n} ∧ ¬ HasNegatives {n : ℤ | Even n}) ∧
      (HasSums {n : ℤ | 10 ≤ n} ∧ ¬ HasNegatives {n : ℤ | 10 ≤ n}) ∧
      ¬ (HasSums {n : ℤ | Odd n} ∧ ¬ HasNegatives {n : ℤ | Odd n}) ∧
      ¬ (HasSums ({0} : Set ℤ) ∧ ¬ HasNegatives ({0} : Set ℤ))) ∧
    ((∀ n : ℤ, 0 < n → ¬ n < 0) ∧ (∀ n : ℤ, 10 ≤ n → ¬ n < 0) ∧
      ∀ m n : ℤ, 10 ≤ m → 10 ≤ n → 20 ≤ m + n) ∧
    (HasSums {n : ℤ | Even n} ∧ HasNegatives {n : ℤ | Even n}) ∧
    (HasSums ({0} : Set ℤ) ∧ HasNegatives ({0} : Set ℤ)) ∧
    (HasNegatives {n : ℤ | Odd n} ∧ Odd (1 : ℤ) ∧ Even (1 + 1 : ℤ) ∧ ¬ Odd (1 + 1 : ℤ)) := by
  have e : HasSums {n : ℤ | Even n} ∧ HasNegatives {n : ℤ | Even n} :=
    ⟨fun _ ha _ hb => Even.add ha hb, fun _ ha => Even.neg ha⟩
  have z : HasSums ({0} : Set ℤ) ∧ HasNegatives ({0} : Set ℤ) := by
    simp [HasSums, HasNegatives]
  have o : ¬ Odd (1 + 1 : ℤ) := by decide
  refine ⟨⟨⟨fun a ha b hb => ?_, fun h => ?_⟩, fun h => h.2 e.2, ⟨fun a ha b hb => ?_, fun h => ?_⟩,
    fun h => o (h.1 1 odd_one 1 odd_one), fun h => h.2 z.2⟩,
    ⟨fun n h => by omega, fun n h => by omega, fun m n h k => by omega⟩, e, z,
    fun _ ha => Odd.neg ha, odd_one, by decide, o⟩
  · simp only [Set.mem_ofPred_eq] at *; omega
  · have := h 1 (by simp); simp at this
  · simp only [Set.mem_ofPred_eq] at *; omega
  · have := h 10 (by simp); simp at this

/-! ### One condition for three -/

/-- The set is the set of elements of a subgroup. -/
def IsSub {G : Type*} [Group G] (S : Set G) : Prop := ∃ L : Subgroup G, (L : Set G) = S

/-- The usual test: a non-empty set that contains `ab⁻¹` for all its `a` and `b` is a subgroup. -/
theorem isSub_of_div {G : Type*} [Group G] {H : Set G} (ne : H.Nonempty)
    (h : ∀ a ∈ H, ∀ b ∈ H, a * b⁻¹ ∈ H) : IsSub H :=
  ⟨Subgroup.ofDiv H ne h, rfl⟩

/-- A set with one element `c ≠ e` is not a subgroup. -/
theorem not_isSub_singleton {G : Type*} [Group G] {c : G} (hc : c ≠ 1) : ¬ IsSub ({c} : Set G) := by
  rintro ⟨L, hL⟩
  have : (1 : G) ∈ (L : Set G) := L.one_mem
  rw [hL] at this
  exact hc (Set.mem_singleton_iff.1 this).symm

/-- If `H` contains `a⁻¹b` for all its `a` and `b`, then it contains `e`, `a⁻¹` and `ab`. -/
theorem chain (G : Type*) [Group G] (H : Set G) (h : ∀ a ∈ H, ∀ b ∈ H, a⁻¹ * b ∈ H) :
    ∀ a ∈ H, ∀ b ∈ H, 1 ∈ H ∧ a⁻¹ ∈ H ∧ a * b ∈ H := by
  intro a ha b hb
  have h1 : (1 : G) ∈ H := by simpa using h a ha a ha
  have h2 : a⁻¹ ∈ H := by simpa using h a ha 1 h1
  exact ⟨h1, h2, by simpa using h _ h2 b hb⟩

/-- If `c³ = e`, then `(cc)⁻¹ = c`. -/
theorem third (G : Type*) [Group G] (c : G) (hc : c ^ 3 = 1) : (c * c)⁻¹ = c := by
  rw [inv_eq_iff_mul_eq_one, ← hc, pow_succ, pow_two]

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/other-single-conditions`. In every group a
non-empty set that contains `a⁻¹b` for all its `a` and `b` is a subgroup, and the same holds for `ba⁻¹`.
It does not hold for `(ab)⁻¹` and for `aba⁻¹`: `{c}` satisfies the third condition if `c³ = e`, it always
satisfies the fourth, and it is not a subgroup if `c ≠ e`. A `c ≠ e` with `c³ = e` exists, for example
among the permutations of three points. The last part is the chain `e`, `a⁻¹`, `ab` of the explanation. -/
theorem other_single_conditions :
    ((∀ (G : Type*) [Group G] (H : Set G), H.Nonempty →
        (∀ a ∈ H, ∀ b ∈ H, a⁻¹ * b ∈ H) → IsSub H) ∧
      (∀ (G : Type*) [Group G] (H : Set G), H.Nonempty →
        (∀ a ∈ H, ∀ b ∈ H, b * a⁻¹ ∈ H) → IsSub H) ∧
      (∃ H : Set (Equiv.Perm (Fin 3)), H.Nonempty ∧
        (∀ a ∈ H, ∀ b ∈ H, (a * b)⁻¹ ∈ H) ∧ ¬ IsSub H) ∧
      (∃ H : Set (Equiv.Perm (Fin 3)), H.Nonempty ∧
        (∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ ∈ H) ∧ ¬ IsSub H)) ∧
    (∀ (G : Type*) [Group G] (c : G),
      (c ^ 3 = 1 → (c * c)⁻¹ = c ∧ ∀ a ∈ ({c} : Set G), ∀ b ∈ ({c} : Set G), (a * b)⁻¹ ∈ ({c} : Set G)) ∧
      (∀ a ∈ ({c} : Set G), ∀ b ∈ ({c} : Set G), a * b * a⁻¹ ∈ ({c} : Set G)) ∧
      (c ≠ 1 → ¬ IsSub ({c} : Set G))) ∧
    (∃ c : Equiv.Perm (Fin 3), c ^ 3 = 1 ∧ c ≠ 1) ∧
    (∀ (G : Type*) [Group G] (H : Set G), (∀ a ∈ H, ∀ b ∈ H, a⁻¹ * b ∈ H) →
      ∀ a ∈ H, ∀ b ∈ H, 1 ∈ H ∧ a⁻¹ ∈ H ∧ a * b ∈ H) := by
  have ex : ∃ c : Equiv.Perm (Fin 3), c ^ 3 = 1 ∧ c ≠ 1 := ⟨finRotate 3, by decide, by decide⟩
  obtain ⟨c, hc, hne⟩ := ex
  refine ⟨⟨fun G _ H ne h => isSub_of_div ne fun a ha b hb => ?_,
    fun G _ H ne h => isSub_of_div ne fun a ha b hb => h b hb a ha,
    ⟨{c}, Set.singleton_nonempty c, ?_, not_isSub_singleton hne⟩,
    ⟨{c}, Set.singleton_nonempty c, ?_, not_isSub_singleton hne⟩⟩,
    fun G _ c => ⟨fun hc => ⟨third G c hc, ?_⟩, ?_, not_isSub_singleton⟩, ⟨c, hc, hne⟩, chain⟩
  · exact (chain G H h a ha _ (chain G H h b hb b hb).2.1).2.2
  · rintro _ rfl _ rfl; exact third _ _ hc
  · rintro _ rfl _ rfl; simp
  · rintro _ rfl _ rfl; exact third _ _ hc
  · rintro _ rfl _ rfl; simp

/-- The last line of the argument: if `(ab⁻¹)² = e` whenever `a² = b² = e`, then the `g` with `g² = e` are a
subgroup. -/
theorem last (G : Type*) [Group G] (h : ∀ a b : G, a ^ 2 = 1 → b ^ 2 = 1 → (a * b⁻¹) ^ 2 = 1) :
    IsSub {g : G | g ^ 2 = 1} :=
  isSub_of_div ⟨1, one_pow 2⟩ fun a ha b hb => h a b ha hb

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/own-inverses`. Let `H` be the set of the `g`
with `g² = e`. Lines 0 and 1 hold in every group: `e` is in `H`, and `(b⁻¹)² = (b²)⁻¹ = e` for `b` in `H`.
Line 2 does not follow: among the permutations of three points there are `a`, `b` in `H` with
`(ab⁻¹)² ≠ a²(b⁻¹)²` and `(ab⁻¹)² ≠ e`. Line 3 would follow from line 2 in every group. The claim is false
for the permutations of three points, and any two different exchanges have square `e` and a product of
order `3`, which is an even permutation. In every group `(ab⁻¹)² = ab⁻¹ab⁻¹`, and this is `a²(b⁻¹)²` exactly
when `b⁻¹` and `a` can be exchanged. In an abelian group `H` is a subgroup. -/
theorem own_inverses :
    ((∀ (G : Type*) [Group G], (1 : G) ∈ {g : G | g ^ 2 = 1} ∧ {g : G | g ^ 2 = 1}.Nonempty) ∧
      (∀ (G : Type*) [Group G] (b : G), b ^ 2 = 1 → b⁻¹ ^ 2 = (b ^ 2)⁻¹ ∧ (b ^ 2)⁻¹ = 1) ∧
      (∃ a b : Equiv.Perm (Fin 3), a ^ 2 = 1 ∧ b ^ 2 = 1 ∧
        (a * b⁻¹) ^ 2 ≠ a ^ 2 * b⁻¹ ^ 2 ∧ (a * b⁻¹) ^ 2 ≠ 1) ∧
      (∀ (G : Type*) [Group G], (∀ a b : G, a ^ 2 = 1 → b ^ 2 = 1 → (a * b⁻¹) ^ 2 = 1) →
        IsSub {g : G | g ^ 2 = 1})) ∧
    ¬ IsSub {g : Equiv.Perm (Fin 3) | g ^ 2 = 1} ∧
    (∀ s t : Equiv.Perm (Fin 3), s.IsSwap → t.IsSwap → s ≠ t →
      s ^ 2 = 1 ∧ t ^ 2 = 1 ∧ orderOf (s * t) = 3 ∧ Equiv.Perm.sign (s * t) = 1) ∧
    (∀ (G : Type*) [Group G] (a b : G), (a * b⁻¹) ^ 2 = a * b⁻¹ * a * b⁻¹ ∧
      ((a * b⁻¹) ^ 2 = a ^ 2 * b⁻¹ ^ 2 ↔ b⁻¹ * a = a * b⁻¹)) ∧
    (∀ (G : Type*) [CommGroup G], IsSub {g : G | g ^ 2 = 1}) := by
  refine ⟨⟨fun G _ => ⟨one_pow 2, 1, one_pow 2⟩, fun G _ b hb => ⟨inv_pow b 2, by rw [hb, inv_one]⟩,
    ⟨Equiv.swap 0 1, Equiv.swap 0 2, by decide, by decide, by decide, by decide⟩, last⟩,
    ?_, ?_, fun G _ a b => ⟨by rw [pow_two]; group, ?_⟩, fun G _ => last G fun a b ha hb => ?_⟩
  · rintro ⟨L, hL⟩
    have m : ∀ g : Equiv.Perm (Fin 3), g ∈ L ↔ g ^ 2 = 1 := fun g => by
      rw [← SetLike.mem_coe, hL]; rfl
    have := (m _).1 (L.mul_mem ((m (Equiv.swap 0 1)).2 (by decide)) ((m (Equiv.swap 0 2)).2 (by decide)))
    exact absurd this (by decide)
  · rintro s t ⟨i, j, hij, rfl⟩ ⟨k, l, hkl, rfl⟩ hne
    have key : ∀ i j k l : Fin 3, i ≠ j → k ≠ l → Equiv.swap i j ≠ Equiv.swap k l →
        (Equiv.swap i j * Equiv.swap k l) ^ 3 = 1 ∧ Equiv.swap i j * Equiv.swap k l ≠ 1 := by
      decide +kernel
    obtain ⟨h3, h1⟩ := key i j k l hij hkl hne
    refine ⟨by simp [pow_two], by simp [pow_two], orderOf_eq_prime h3 h1, ?_⟩
    simp [Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hkl]
  · constructor
    · intro h
      have h' : a * (b⁻¹ * a) * b⁻¹ = a * (a * b⁻¹) * b⁻¹ := by
        simpa only [pow_two, mul_assoc] using h
      exact mul_left_cancel (mul_right_cancel h')
    · intro h
      calc (a * b⁻¹) ^ 2 = a * (b⁻¹ * a) * b⁻¹ := by simp only [pow_two, mul_assoc]
        _ = a ^ 2 * b⁻¹ ^ 2 := by rw [h]; simp only [pow_two, mul_assoc]
  · rw [mul_pow, inv_pow, ha, hb, inv_one, one_mul]

/-! ### Products in a finite set -/

/-- If `a` has the order `n ≥ 2`, then `n - 1` is the least number of terms `a + ⋯ + a` for `-a`. -/
theorem least_terms {A : Type*} [AddGroup A] (a : A) (n : ℕ) (hn : 2 ≤ n) (h : addOrderOf a = n) :
    IsLeast {k : ℕ | 1 ≤ k ∧ k • a = -a} (n - 1) := by
  constructor
  · refine ⟨by omega, eq_neg_of_add_eq_zero_left ?_⟩
    rw [← succ_nsmul, show n - 1 + 1 = n by omega, ← h, addOrderOf_nsmul_eq_zero]
  · rintro k ⟨_, hk⟩
    have : (k + 1) • a = 0 := by rw [succ_nsmul, hk, neg_add_cancel]
    have := Nat.le_of_dvd (Nat.succ_pos k) (addOrderOf_dvd_of_nsmul_eq_zero this)
    omega

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/negatives-as-sums`. The least `k ≥ 1` for which
`k` terms `a + ⋯ + a` give `-a` is `3`, `2`, `1`, `11` for the hours `3`, `8`, `6`, `1`. Their orders are
`4`, `3`, `2`, `12`, and in every group an element of order `n ≥ 2` needs `n - 1` terms.
`3 + 3 + 3 = 9` and `9 + 3 = 0`. -/
theorem negatives_as_sums :
    (IsLeast {k : ℕ | 1 ≤ k ∧ k • (3 : ZMod 12) = -3} 3 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ k • (8 : ZMod 12) = -8} 2 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ k • (6 : ZMod 12) = -6} 1 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ k • (1 : ZMod 12) = -1} 11) ∧
    (addOrderOf (3 : ZMod 12) = 4 ∧ addOrderOf (8 : ZMod 12) = 3 ∧ addOrderOf (6 : ZMod 12) = 2 ∧
      addOrderOf (1 : ZMod 12) = 12) ∧
    (∀ (A : Type*) [AddGroup A] (a : A) (n : ℕ), 2 ≤ n → addOrderOf a = n →
      IsLeast {k : ℕ | 1 ≤ k ∧ k • a = -a} (n - 1)) ∧
    ((3 : ZMod 12) + 3 + 3 = 9 ∧ (9 : ZMod 12) + 3 = 0) := by
  have h3 : addOrderOf (3 : ZMod 12) = 4 :=
    (addOrderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩
  have h8 : addOrderOf (8 : ZMod 12) = 3 :=
    (addOrderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩
  have h6 : addOrderOf (6 : ZMod 12) = 2 :=
    (addOrderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩
  have h1 : addOrderOf (1 : ZMod 12) = 12 :=
    (addOrderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide +kernel⟩
  exact ⟨⟨least_terms 3 4 (by norm_num) h3, least_terms 8 3 (by norm_num) h8,
    least_terms 6 2 (by norm_num) h6, least_terms 1 12 (by norm_num) h1⟩, ⟨h3, h8, h6, h1⟩,
    fun A _ a n => least_terms a n, by decide, by decide⟩

/-- The residues in `S` are the elements of a subgroup of the group of units modulo `7`. -/
def IsSubModSeven (S : Set (ZMod 7)) : Prop :=
  ∃ L : Subgroup (ZMod 7)ˣ, (fun u : (ZMod 7)ˣ => (u : ZMod 7)) '' (L : Set (ZMod 7)ˣ) = S

/-- A list of residues with `1`, with all products, and with inverses, is a subgroup. -/
theorem isSubModSeven_of (T : Finset (ZMod 7)) (h1 : 1 ∈ T) (hm : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T)
    (hi : ∀ x ∈ T, ∀ y, x * y = 1 → y ∈ T) (hu : ∀ x ∈ T, ∃ y, x * y = 1) :
    IsSubModSeven (T : Set (ZMod 7)) := by
  refine ⟨{ carrier := {u | (u : ZMod 7) ∈ T}
            one_mem' := by simpa using h1
            mul_mem' := fun {u v} hu hv => by simpa using hm _ hu _ hv
            inv_mem' := fun {u} hu => hi _ hu _ (by simp) }, ?_⟩
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro hx
    obtain ⟨y, hy⟩ := hu x hx
    exact ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, hx, rfl⟩

/-- A subgroup contains with two residues also their product. -/
theorem IsSubModSeven.mul {S : Set (ZMod 7)} (h : IsSubModSeven S) {x y : ZMod 7} (hx : x ∈ S)
    (hy : y ∈ S) : x * y ∈ S := by
  obtain ⟨L, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u * v, L.mul_mem hu hv, by simp⟩

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/subgroups-modulo-seven`. The invertible
residues modulo `7` are `1, …, 6`. Of the five sets the subgroups are `{1, 6}`, `{1, 2, 4}` and `{1}`. The
sets `{1, 3, 5}` and `{2, 4, 6}` are not: `3 · 3 = 2` and `2 · 4 = 1` are missing. The other products are
those of the explanation, and in every group a finite non-empty set with all products is a subgroup. -/
theorem subgroups_modulo_seven :
    (IsSubModSeven {1, 6} ∧ IsSubModSeven {1, 2, 4} ∧ ¬ IsSubModSeven {1, 3, 5} ∧
      ¬ IsSubModSeven {2, 4, 6} ∧ IsSubModSeven {1}) ∧
    IsSubModSeven {1, 2, 3, 4, 5, 6} ∧ (∀ x : ZMod 7, IsUnit x ↔ x ∈ ({1, 2, 3, 4, 5, 6} : Set (ZMod 7))) ∧
    ((6 * 6 : ZMod 7) = 1 ∧ (2 * 2 : ZMod 7) = 4 ∧ (2 * 4 : ZMod 7) = 1 ∧ (4 * 4 : ZMod 7) = 2) ∧
    ((3 * 3 : ZMod 7) = 2 ∧ (2 : ZMod 7) ∉ ({1, 3, 5} : Set (ZMod 7)) ∧
      (1 : ZMod 7) ∉ ({2, 4, 6} : Set (ZMod 7))) ∧
    (∀ (G : Type*) [Group G] (H : Set G), H.Finite → H.Nonempty → (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) →
      IsSub H) := by
  have n3 : (2 : ZMod 7) ∉ ({1, 3, 5} : Set (ZMod 7)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have n4 : (1 : ZMod 7) ∉ ({2, 4, 6} : Set (ZMod 7)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  refine ⟨⟨?_, ?_, fun h => n3 ?_, fun h => n4 ?_, ?_⟩, ?_, fun x => ?_, by decide,
    ⟨by decide, n3, n4⟩, ?_⟩
  · simpa using isSubModSeven_of {1, 6} (by decide) (by decide) (by decide) (by decide)
  · simpa using isSubModSeven_of {1, 2, 4} (by decide) (by decide) (by decide) (by decide)
  · have := h.mul (x := 3) (y := 3) (by simp) (by simp)
    rwa [show (3 * 3 : ZMod 7) = 2 by decide] at this
  · have := h.mul (x := 2) (y := 4) (by simp) (by simp)
    rwa [show (2 * 4 : ZMod 7) = 1 by decide] at this
  · simpa using isSubModSeven_of {1} (by decide) (by decide) (by decide) (by decide)
  · simpa using isSubModSeven_of {1, 2, 3, 4, 5, 6} (by decide) (by decide) (by decide) (by decide)
  · rw [isUnit_iff_exists_inv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  · intro G _ H fin ne h
    refine isSub_of_div ne fun a ha b hb => h a ha _ ?_
    have := fin.to_subtype
    let f : H → H := fun x => ⟨b * x, h b hb x x.2⟩
    have hf : Function.Injective f := fun x y e => Subtype.ext (mul_left_cancel (Subtype.ext_iff.1 e))
    have hs := Finite.surjective_of_injective hf
    obtain ⟨x, hx⟩ := hs ⟨b, hb⟩
    have x1 : (x : G) = 1 := mul_eq_left.1 (Subtype.ext_iff.1 hx)
    obtain ⟨y, hy⟩ := hs x
    have y1 : b * (y : G) = 1 := (Subtype.ext_iff.1 hy).trans x1
    rw [inv_eq_of_mul_eq_one_right y1]
    exact y.2

/-! ### What must be there, and how many there are -/

/-- If `T` is closed under sums and negatives, contains `a`, `b` and `0`, and consists of sums of multiples
of `a` and `b`, then it is the smallest subgroup with `a` and `b`. -/
theorem least_subgroup (a b : ZMod 12) (T : Finset (ZMod 12)) (ha : a ∈ T) (hb : b ∈ T) (h0 : 0 ∈ T)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) (hn : ∀ x ∈ T, -x ∈ T)
    (hm : ∀ t ∈ T, ∃ m n : Fin 12, t = m.val • a + n.val • b) :
    IsLeast {n | ∃ L : AddSubgroup (ZMod 12), a ∈ L ∧ b ∈ L ∧ Nat.card L = n} T.card ∧
    ∀ L : AddSubgroup (ZMod 12), a ∈ L → b ∈ L → (T : Set (ZMod 12)) ⊆ L := by
  have sub : ∀ L : AddSubgroup (ZMod 12), a ∈ L → b ∈ L → (T : Set (ZMod 12)) ⊆ L := by
    intro L h1 h2 t ht
    obtain ⟨m, n, rfl⟩ := hm t ht
    exact L.add_mem (L.nsmul_mem h1 _) (L.nsmul_mem h2 _)
  refine ⟨⟨⟨{ carrier := T, zero_mem' := h0, add_mem' := fun {x y} hx hy => hT x hx y hy
              neg_mem' := fun {x} hx => hn x hx }, ha, hb, ?_⟩, ?_⟩, sub⟩
  · exact (Nat.card_coe_set_eq _).trans (Set.ncard_coe_finset T)
  · rintro n ⟨L, h1, h2, rfl⟩
    rw [← Set.ncard_coe_finset T]
    exact (Set.ncard_le_ncard (sub L h1 h2) (Set.toFinite _)).trans_eq (Nat.card_coe_set_eq _).symm

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/hours-in-a-subgroup`. The least number of
elements of a subgroup of the clock with the two hours given is `6`, `12`, `3`, `4`. A subgroup with `4` and
`6` contains `2` and all even hours; one with `8` and `9` contains `1` and all hours; `{0, 4, 8}` is a
subgroup; and a subgroup with `9` contains `6`, `3` and `0`, which together with `9` are a subgroup. -/
theorem hours_in_a_subgroup :
    (IsLeast {n | ∃ L : AddSubgroup (ZMod 12), 4 ∈ L ∧ 6 ∈ L ∧ Nat.card L = n} 6 ∧
      IsLeast {n | ∃ L : AddSubgroup (ZMod 12), 8 ∈ L ∧ 9 ∈ L ∧ Nat.card L = n} 12 ∧
      IsLeast {n | ∃ L : AddSubgroup (ZMod 12), 4 ∈ L ∧ 8 ∈ L ∧ Nat.card L = n} 3 ∧
      IsLeast {n | ∃ L : AddSubgroup (ZMod 12), 6 ∈ L ∧ 9 ∈ L ∧ Nat.card L = n} 4) ∧
    (∀ L : AddSubgroup (ZMod 12), 4 ∈ L → 6 ∈ L → 2 ∈ L ∧ ({0, 2, 4, 6, 8, 10} : Set (ZMod 12)) ⊆ L) ∧
    (∀ L : AddSubgroup (ZMod 12), 8 ∈ L → 9 ∈ L → 1 ∈ L ∧ L = ⊤) ∧
    (∃ L : AddSubgroup (ZMod 12), (L : Set (ZMod 12)) = {0, 4, 8}) ∧
    (∀ L : AddSubgroup (ZMod 12), 9 ∈ L → 6 ∈ L ∧ 3 ∈ L ∧ 0 ∈ L) ∧
    (∃ L : AddSubgroup (ZMod 12), (L : Set (ZMod 12)) = {0, 3, 6, 9}) := by
  have h1 := least_subgroup 4 6 {0, 2, 4, 6, 8, 10} (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  have h2 := least_subgroup 8 9 Finset.univ (by decide) (by decide) (by decide) (by simp)
    (by simp) (by decide +kernel)
  have h3 := least_subgroup 4 8 {0, 4, 8} (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  have h4 := least_subgroup 6 9 {0, 3, 6, 9} (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  refine ⟨⟨h1.1, h2.1, h3.1, h4.1⟩, fun L a b => ⟨h1.2 L a b (by decide), ?_⟩,
    fun L a b => ⟨h2.2 L a b (by simp), ?_⟩, ?_, fun L a => ?_, ?_⟩
  · simpa using h1.2 L a b
  · exact eq_top_iff.2 fun x _ => h2.2 L a b (by simp)
  · exact ⟨{ carrier := {0, 4, 8}, zero_mem' := by simp
             add_mem' := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
             neg_mem' := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide }, rfl⟩
  · have h6 : (6 : ZMod 12) ∈ L := by
      have := L.nsmul_mem a 2; rwa [show 2 • (9 : ZMod 12) = 6 by decide] at this
    exact ⟨h6, h4.2 L h6 a (by decide), L.zero_mem⟩
  · exact ⟨{ carrier := {0, 3, 6, 9}, zero_mem' := by simp
             add_mem' := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
             neg_mem' := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide }, rfl⟩

/-- The lists of residues modulo `n` that contain `0`, all sums and all negatives. -/
def closedLists (n : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  Finset.univ.filter fun T => 0 ∈ T ∧ (∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) ∧ ∀ x ∈ T, -x ∈ T

/-- The subgroups of the residues modulo `n` are these lists. -/
theorem range_subgroups (n : ℕ) [NeZero n] :
    Set.range (fun L : AddSubgroup (ZMod n) => (L : Set (ZMod n))) =
      (fun T : Finset (ZMod n) => (T : Set (ZMod n))) '' (closedLists n) := by
  classical
  ext S
  constructor
  · rintro ⟨L, rfl⟩
    refine ⟨(L : Set (ZMod n)).toFinite.toFinset, ?_, by simp⟩
    simp only [closedLists, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset, SetLike.mem_coe]
    exact ⟨L.zero_mem, fun x hx y hy => L.add_mem hx hy, fun x hx => L.neg_mem hx⟩
  · rintro ⟨T, hT, rfl⟩
    simp only [closedLists, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hT
    exact ⟨{ carrier := T, zero_mem' := hT.1, add_mem' := fun {x y} hx hy => hT.2.1 x hx y hy
             neg_mem' := fun {x} hx => hT.2.2 x hx }, rfl⟩

/-- So there are as many subgroups as lists. -/
theorem card_subgroups (n : ℕ) [NeZero n] :
    Nat.card (AddSubgroup (ZMod n)) = (closedLists n).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Finset.coe_injective,
    ← range_subgroups, ← Set.image_univ, Set.ncard_image_of_injective _ SetLike.coe_injective,
    Set.ncard_univ]

/-- The subgroup `{e, a}`, for `a² = e`. -/
def pair {G : Type*} [Group G] (a : G) (h : a ^ 2 = 1) : Subgroup G where
  carrier := {1, a}
  one_mem' := by simp
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · simp
    · simp
    · simp
    · left; rw [← pow_two, h]
  inv_mem' := by
    rintro x (rfl | rfl)
    · simp
    · right; exact inv_eq_of_mul_eq_one_right (by rw [← pow_two, h])

/-- The elements of `{e, a}`. -/
theorem mem_pair {G : Type*} [Group G] {a x : G} {h : a ^ 2 = 1} : x ∈ pair a h ↔ x = 1 ∨ x = a :=
  Iff.rfl

/-- `G` consists of four different elements `e, a, b, c` with `a² = b² = c² = e`, and the product of two
different ones among `a, b, c` is the third. -/
structure IsFour {G : Type*} [Group G] (a b c : G) : Prop where
  all : ∀ x : G, x = 1 ∨ x = a ∨ x = b ∨ x = c
  ne : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
  sq : a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ c ^ 2 = 1
  mul : a * b = c ∧ b * a = c ∧ a * c = b ∧ c * a = b ∧ b * c = a ∧ c * b = a

/-- The subgroups of such a group. -/
theorem IsFour.subgroups {G : Type*} [Group G] {a b c : G} (h : IsFour a b c) :
    (∀ L : Subgroup G, L = ⊥ ∨ L = pair a h.sq.1 ∨ L = pair b h.sq.2.1 ∨ L = pair c h.sq.2.2 ∨ L = ⊤) ∧
    Nat.card (Subgroup G) = 5 := by
  obtain ⟨a1, b1, c1, ab, ac, bc⟩ := h.ne
  obtain ⟨m1, -, m3, -, m5, -⟩ := h.mul
  have all : ∀ L : Subgroup G,
      L = ⊥ ∨ L = pair a h.sq.1 ∨ L = pair b h.sq.2.1 ∨ L = pair c h.sq.2.2 ∨ L = ⊤ := by
    intro L
    have hab : a ∈ L → b ∈ L → c ∈ L := fun x y => m1 ▸ L.mul_mem x y
    have hac : a ∈ L → c ∈ L → b ∈ L := fun x y => m3 ▸ L.mul_mem x y
    have hbc : b ∈ L → c ∈ L → a ∈ L := fun x y => m5 ▸ L.mul_mem x y
    have ext' : ∀ M : Subgroup G, (a ∈ L ↔ a ∈ M) → (b ∈ L ↔ b ∈ M) → (c ∈ L ↔ c ∈ M) → L = M := by
      intro M h1 h2 h3
      ext x
      rcases h.all x with rfl | rfl | rfl | rfl
      · simp [L.one_mem, M.one_mem]
      · exact h1
      · exact h2
      · exact h3
    by_cases ha : a ∈ L <;> by_cases hb : b ∈ L <;> by_cases hc : c ∈ L
    · right; right; right; right; apply ext' <;> simp [ha, hb, hc]
    · exact absurd (hab ha hb) hc
    · exact absurd (hac ha hc) hb
    · right; left; apply ext' <;> simp [ha, hb, hc, mem_pair, b1, c1, ab.symm, ac.symm]
    · exact absurd (hbc hb hc) ha
    · right; right; left; apply ext' <;> simp [ha, hb, hc, mem_pair, a1, c1, ab, bc.symm]
    · right; right; right; left; apply ext' <;> simp [ha, hb, hc, mem_pair, a1, b1, ac, bc]
    · left; apply ext' <;> simp [ha, hb, hc, a1, b1, c1]
  refine ⟨all, ?_⟩
  classical
  have sep : ∀ {L M : Subgroup G} (x : G), x ∈ L → x ∉ M → L ≠ M := fun x h1 h2 e => h2 (e ▸ h1)
  have pa : a ∈ pair a h.sq.1 := Or.inr rfl
  have pb : b ∈ pair b h.sq.2.1 := Or.inr rfl
  have pc : c ∈ pair c h.sq.2.2 := Or.inr rfl
  have e : (Set.univ : Set (Subgroup G)) =
      (({⊥, pair a h.sq.1, pair b h.sq.2.1, pair c h.sq.2.2, ⊤} : Finset (Subgroup G)) : Set _) := by
    ext L; simpa using all L
  rw [← Set.ncard_univ, e, Set.ncard_coe_finset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact (sep a (Subgroup.mem_top a) (by simp [mem_pair, a1, ac])).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sep b pb (by simp [mem_pair, b1, bc]),
      (sep a (Subgroup.mem_top a) (by simp [mem_pair, a1, ab])).symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sep a pa (by simp [mem_pair, a1, ab]), sep a pa (by simp [mem_pair, a1, ac]),
      (sep b (Subgroup.mem_top b) (by simp [mem_pair, b1, ab.symm])).symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(sep a pa (by simp [a1])).symm, (sep b pb (by simp [b1])).symm,
      (sep c pc (by simp [c1])).symm, (sep a (Subgroup.mem_top a) (by simp [a1])).symm⟩

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/count-the-subgroups`. The residues modulo `5`
have `2` subgroups, those modulo `6` have `4`, and every group `{e, a, b, c}` as described has `5`. Modulo
`5` a subgroup with an element other than `0` is everything. Modulo `6` the subgroups are `{0}`, `{0, 3}`,
`{0, 2, 4}` and everything. In the last group they are `{e}`, `{e, a}`, `{e, b}`, `{e, c}` and everything,
and a subgroup with two of `a, b, c` contains the third. There is such a group. -/
theorem count_the_subgroups :
    (Nat.card (AddSubgroup (ZMod 5)) = 2 ∧ Nat.card (AddSubgroup (ZMod 6)) = 4 ∧
      ∀ (G : Type*) [Group G] (a b c : G), IsFour a b c → Nat.card (Subgroup G) = 5) ∧
    (∀ L : AddSubgroup (ZMod 5), ∀ x ∈ L, x ≠ 0 → L = ⊤) ∧
    Set.range (fun L : AddSubgroup (ZMod 6) => (L : Set (ZMod 6))) =
      {{0}, {0, 3}, {0, 2, 4}, Set.univ} ∧
    (∀ (G : Type*) [Group G] (a b c : G), IsFour a b c →
      Set.range (fun L : Subgroup G => (L : Set G)) = {{1}, {1, a}, {1, b}, {1, c}, Set.univ} ∧
      ∀ L : Subgroup G, (a ∈ L → b ∈ L → c ∈ L) ∧ (a ∈ L → c ∈ L → b ∈ L) ∧
        (b ∈ L → c ∈ L → a ∈ L)) ∧
    (∃ a b c : Multiplicative (ZMod 2 × ZMod 2), IsFour a b c) := by
  refine ⟨⟨?_, ?_, fun G _ a b c h => h.subgroups.2⟩, fun L x hx h0 => ?_, ?_,
    fun G _ a b c h => ⟨?_, fun L => ⟨fun x y => h.mul.1 ▸ L.mul_mem x y,
      fun x y => h.mul.2.2.1 ▸ L.mul_mem x y, fun x y => h.mul.2.2.2.2.1 ▸ L.mul_mem x y⟩⟩, ?_⟩
  · rw [card_subgroups]; decide +kernel
  · rw [card_subgroups]; decide +kernel
  · have key : ∀ x : ZMod 5, x ≠ 0 → ∀ y : ZMod 5, ∃ n : Fin 5, y = n.val • x := by decide +kernel
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨n, rfl⟩ := key x h0 y
    exact L.nsmul_mem hx _
  · have : closedLists 6 = {{0}, {0, 3}, {0, 2, 4}, Finset.univ} := by decide +kernel
    rw [range_subgroups, this]
    simp [Set.image_insert_eq]
  · ext S
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨L, rfl⟩
      rcases h.subgroups.1 L with rfl | rfl | rfl | rfl | rfl
      · left; simp
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; simp
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⊥, by simp⟩
      · exact ⟨pair a h.sq.1, rfl⟩
      · exact ⟨pair b h.sq.2.1, rfl⟩
      · exact ⟨pair c h.sq.2.2, rfl⟩
      · exact ⟨⊤, by simp⟩
  · exact ⟨.ofAdd (1, 0), .ofAdd (0, 1), .ofAdd (1, 1), by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

/-! ### In both, or in one of them -/

/-- The set of integers is the set of elements of a subgroup under addition. -/
def IsAddSub (S : Set ℤ) : Prop := ∃ L : AddSubgroup ℤ, (L : Set ℤ) = S

/-- The multiples of `d` are a subgroup. -/
theorem isAddSub_multiples (d : ℤ) : IsAddSub {n | d ∣ n} :=
  ⟨AddSubgroup.zmultiples d, by ext n; simp [Int.mem_zmultiples_iff]⟩

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/fours-and-sixes`. `H` is the set of multiples
of `4` and `K` that of `6`. The numbers in both are a subgroup, the multiples of `12`. The sums `h + k` are a
subgroup, the even numbers, and `6 - 4 = 2` is one of them. The union is not a subgroup: it contains `4`
and `6` but not `10`. The numbers in `H` and not in `K` are not a subgroup: `0` is missing. -/
theorem fours_and_sixes :
    let H : Set ℤ := {n | 4 ∣ n}
    let K : Set ℤ := {n | 6 ∣ n}
    let sums : Set ℤ := {n | ∃ h ∈ H, ∃ k ∈ K, n = h + k}
    (IsAddSub (H ∩ K) ∧ ¬ IsAddSub (H ∪ K) ∧ IsAddSub sums ∧ ¬ IsAddSub (H \ K)) ∧
    (IsAddSub H ∧ IsAddSub K) ∧
    H ∩ K = {n | 12 ∣ n} ∧ (sums = {n | Even n} ∧ (6 - 4 : ℤ) = 2 ∧ 2 ∈ sums) ∧
    (4 ∈ H ∪ K ∧ 6 ∈ H ∪ K ∧ (4 + 6 : ℤ) = 10 ∧ 10 ∉ H ∪ K) ∧ 0 ∉ H \ K := by
  intro H K sums
  have e1 : H ∩ K = {n | 12 ∣ n} := by
    ext n; simp only [H, K, Set.mem_inter_iff, Set.mem_ofPred_eq]; omega
  have e2 : sums = {n | Even n} := by
    ext n
    simp only [sums, H, K, Set.mem_ofPred_eq, even_iff_two_dvd]
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩; omega
    · rintro ⟨m, rfl⟩; exact ⟨-4 * m, by omega, 6 * m, by omega, by ring⟩
  have u4 : (4 : ℤ) ∈ H ∪ K := by simp [H]
  have u6 : (6 : ℤ) ∈ H ∪ K := by simp [K]
  have u10 : (10 : ℤ) ∉ H ∪ K := by simp only [H, K, Set.mem_union, Set.mem_ofPred_eq]; omega
  have z : (0 : ℤ) ∉ H \ K := by simp [K]
  refine ⟨⟨e1 ▸ isAddSub_multiples 12, ?_, ?_, ?_⟩, ⟨isAddSub_multiples 4, isAddSub_multiples 6⟩,
    e1, ⟨e2, by norm_num, by rw [e2]; exact even_two⟩, ⟨u4, u6, by norm_num, u10⟩, z⟩
  · rintro ⟨L, hL⟩
    rw [← hL] at u4 u6 u10
    exact u10 (by simpa using L.add_mem u4 u6)
  · rw [e2]; simpa only [even_iff_two_dvd] using isAddSub_multiples 2
  · rintro ⟨L, hL⟩
    rw [← hL] at z
    exact z L.zero_mem

/-- Where `hk` lies, if `h` is in `H` and not in `K`, and `k` is in `K`. -/
theorem where_product (G : Type*) [Group G] (H K : Subgroup G) (h k : G) (hH : h ∈ H) (hK : h ∉ K)
    (kK : k ∈ K) :
    h * k ∉ K ∧ (h * k ∈ H ↔ k ∈ H) ∧ (h * k ∈ H ∨ h * k ∈ K ↔ k ∈ H) ∧ h = h * k * k⁻¹ := by
  have n : h * k ∉ K := fun x => hK ((K.mul_mem_cancel_right kK).1 x)
  have i : h * k ∈ H ↔ k ∈ H := H.mul_mem_cancel_left hH
  exact ⟨n, i, by rw [or_iff_left n, i], by group⟩

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/one-outside`. Option 0 holds in every group:
`hk` is not in `K`, since `h = (hk)k⁻¹`. Options 1 and 2 fail in every group for `k = e`, when `hk = h` is in
`H`. Option 3 fails whenever `k` is not in `H`. In all, `hk` is in `H` exactly when `k` is. The last part
gives two subgroups of the permutations of three points for which all this occurs. -/
theorem one_outside :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (h k : G), h ∈ H → h ∉ K → k ∈ K →
      h * k ∉ K ∧ (h * k ∈ H ↔ k ∈ H) ∧ (h * k ∈ H ∨ h * k ∈ K ↔ k ∈ H) ∧ h = h * k * k⁻¹) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (h : G), h ∈ H → h ∉ K →
      (1 : G) ∈ K ∧ h * 1 = h ∧ ¬ (h * 1 ∉ H) ∧ ¬ (h * 1 ∉ H ∧ h * 1 ∉ K)) ∧
    (∃ (H K : Subgroup (Equiv.Perm (Fin 3))) (h k : Equiv.Perm (Fin 3)), h ∈ H ∧ h ∉ K ∧ k ∈ K ∧
      k ∉ H ∧ ¬ (h * k ∈ H ∨ h * k ∈ K)) := by
  refine ⟨where_product, fun G _ H K h hH hK => ⟨K.one_mem, mul_one h, ?_, ?_⟩, ?_⟩
  · simpa using hH
  · simp [hH]
  · have s : ∀ i j : Fin 3, Equiv.swap i j ^ 2 = 1 := fun i j => by simp [pow_two]
    have h1 : Equiv.swap (0 : Fin 3) 1 ∉ pair (Equiv.swap (0 : Fin 3) 2) (s 0 2) := by
      rw [mem_pair]; decide
    have h2 : Equiv.swap (0 : Fin 3) 2 ∉ pair (Equiv.swap (0 : Fin 3) 1) (s 0 1) := by
      rw [mem_pair]; decide
    exact ⟨pair _ (s 0 1), pair _ (s 0 2), _, _, Or.inr rfl, h1, Or.inr rfl, h2,
      fun x => h2 ((where_product _ _ _ _ _ (Or.inr rfl) h1 (Or.inr rfl)).2.2.1.1 x)⟩

/-- Drill `dev.grp.foundations.subgroup-tests.what-to-check/growing-subgroups`. In every group the union of
subgroups `H₁ ⊆ H₂ ⊆ H₃ ⊆ ⋯` is a subgroup. Of two subgroups in the list one contains the other, and if `a`
lies in the one and `b` in the other, then `ab⁻¹` lies in the larger one. -/
theorem growing_subgroups :
    ∀ (G : Type*) [Group G] (H : ℕ → Subgroup G), (∀ n, H n ≤ H (n + 1)) →
      IsSub (⋃ n, (H n : Set G)) ∧ (∀ i j, H i ≤ H j ∨ H j ≤ H i) ∧
      ∀ i j, ∀ a ∈ H i, ∀ b ∈ H j, a * b⁻¹ ∈ H (max i j) := by
  intro G _ H h
  have mono : Monotone H := monotone_nat_of_le_succ h
  have key : ∀ i j, ∀ a ∈ H i, ∀ b ∈ H j, a * b⁻¹ ∈ H (max i j) := fun i j a ha b hb =>
    (H _).mul_mem (mono (le_max_left i j) ha) ((H _).inv_mem (mono (le_max_right i j) hb))
  refine ⟨isSub_of_div ⟨1, Set.mem_iUnion.2 ⟨0, (H 0).one_mem⟩⟩ fun a ha b hb => ?_, fun i j => ?_, key⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hb
    exact Set.mem_iUnion.2 ⟨_, key i j a hi b hj⟩
  · exact (le_total i j).imp (fun x => mono x) (fun x => mono x)

end Arche.Drills.Items.WhatToCheck
