import Mathlib

namespace Arche.Lessons.Cosets.QuotientRoutes

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

-- grp.cosets.quotient-group.proof-axioms-descend
theorem axiomsDescend :
    (∀ a b : G, (a : G ⧸ N) * b = (↑(a * b) : G ⧸ N)) ∧
    (∀ x y z : G ⧸ N, x * y * z = x * (y * z)) ∧
    (∀ a : G, (1 : G ⧸ N) * a = a ∧ (a : G ⧸ N) * 1 = a) ∧
    (∀ a : G, (↑(a⁻¹) : G ⧸ N) * a = 1 ∧ (a : G ⧸ N) * ↑(a⁻¹) = 1) ∧
    (∀ a : G, ∀ k : ℤ, (a : G ⧸ N) ^ k = ↑(a ^ k)) ∧
    Cardinal.mk (G ⧸ N) = Cardinal.mk (Set.range fun a : G => a • (N : Set G)) ∧
    Nat.card (G ⧸ N) = N.index ∧
    (Finite G → Nat.card (G ⧸ N) = Nat.card G / Nat.card N) ∧
    (∀ a b : G, ((a : G ⧸ N) = b ↔ a⁻¹ * b ∈ N) ∧
      ((a : G ⧸ N) = b ↔ ∃ n ∈ N, b = a * n)) ∧
    (∀ b : G, (b : G ⧸ N) = 1 ↔ b ∈ N) := by
  -- s1: multiplication on the quotient supplied by normality.
  have s1 (a b : G) : (a : G ⧸ N) * b = (↑(a * b) : G ⧸ N) := rfl
  refine ⟨s1, ?_, ?_, ?_, ?_, ?_, N.index_eq_card.symm, ?_, ?_⟩
  · -- s2
    intro x y z
    obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := _root_.QuotientGroup.mk'_surjective N y
    obtain ⟨c, rfl⟩ := _root_.QuotientGroup.mk'_surjective N z
    exact congrArg (_root_.QuotientGroup.mk' N) (mul_assoc a b c)
  · -- s3
    intro a
    exact ⟨congrArg (_root_.QuotientGroup.mk' N) (one_mul a),
      congrArg (_root_.QuotientGroup.mk' N) (mul_one a)⟩
  · -- s4
    intro a
    exact ⟨congrArg (_root_.QuotientGroup.mk' N) (inv_mul_cancel a),
      congrArg (_root_.QuotientGroup.mk' N) (mul_inv_cancel a)⟩
  · -- s5
    intro a k
    have pos (n : ℕ) : (a : G ⧸ N) ^ n = ↑(a ^ n) := by
      induction n with
      | zero => rw [pow_zero, pow_zero]; rfl
      | succ n ih => rw [pow_succ, ih, s1, pow_succ]
    cases k with
    | ofNat n =>
      change (a : G ⧸ N) ^ (n : ℤ) = ↑(a ^ (n : ℤ))
      simpa only [zpow_natCast] using pos n
    | negSucc n => rw [zpow_negSucc, zpow_negSucc, pos]; rfl
  · -- s6: count actual cosets even at infinite cardinality.
    let f : G ⧸ N → Set.range (fun a : G => a • (N : Set G)) :=
      fun x => ⟨x.out • (N : Set G), x.out, rfl⟩
    have rep (x : G ⧸ N) : (x.out : G ⧸ N) = x := Quotient.out_eq x
    apply Cardinal.mk_congr (Equiv.ofBijective f ?_)
    constructor
    · intro x y h
      exact (rep x).symm.trans ((_root_.QuotientGroup.eq.mpr
        ((leftCoset_eq_iff N).mp (congrArg Subtype.val h))).trans (rep y))
    · rintro ⟨_, a, rfl⟩
      exact ⟨a, Subtype.ext ((leftCoset_eq_iff N).mpr (_root_.QuotientGroup.eq.mp (rep a)))⟩
  · intro h
    exact N.index_eq_card.symm.trans N.index_eq_card_div
  · -- s7
    have test (a b : G) : (a : G ⧸ N) = b ↔ a⁻¹ * b ∈ N := _root_.QuotientGroup.eq
    refine ⟨fun a b => ⟨test a b, (test a b).trans ⟨?_, ?_⟩⟩, ?_⟩
    · exact fun h => ⟨_, h, (mul_inv_cancel_left a b).symm⟩
    · rintro ⟨n, hn, rfl⟩
      rwa [inv_mul_cancel_left]
    · intro b
      rw [eq_comm]
      change (↑(1 : G) : G ⧸ N) = b ↔ b ∈ N
      simpa only [inv_one, one_mul] using test 1 b

-- grp.cosets.quotient-group.proof-set-product-of-cosets
theorem setProduct (a b c : G) :
    let S := (N : Set G)
    (a • S) * (b • S) = (a * b) • S ∧
    ((a • S) * (b • S)) * (c • S) = (a • S) * ((b • S) * (c • S)) ∧
    (S * (a • S) = a • S ∧ (a • S) * S = a • S) ∧
    ((a⁻¹ • S) * (a • S) = S ∧ (a • S) * (a⁻¹ • S) = S) := by
  intro S
  have s1 (x y : G) : (x • S) * (y • S) = (x * y) • S := by
    have move : S * {y} = {y} * S := by
      rw [Set.mul_singleton, Set.singleton_mul]
      exact (eq_cosets_of_normal N inferInstance y).symm
    have idem : S * S = S := by
      ext z
      constructor
      · intro h
        obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp h
        exact N.mul_mem hu hv
      · exact fun hz => Set.mem_mul.mpr ⟨1, N.one_mem, z, hz, one_mul z⟩
    have singleton (g : G) : g • S = {g} * S := by rw [Set.singleton_mul]; rfl
    rw [singleton x, singleton y, singleton (x * y)]
    calc
      _ = {x} * (S * {y}) * S := by simp only [mul_assoc]
      _ = {x} * ({y} * S) * S := by rw [move]
      _ = ({x} * {y}) * (S * S) := by simp only [mul_assoc]
      _ = _ := by rw [Set.singleton_mul_singleton, idem]
  -- s2: associativity in Set G.
  refine ⟨s1 a b, mul_assoc _ _ _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  -- s3
  · simpa only [one_smul, one_mul] using s1 1 a
  · simpa only [one_smul, mul_one] using s1 a 1
  -- s4
  · simpa only [inv_mul_cancel, one_smul] using s1 a⁻¹ a
  · simpa only [mul_inv_cancel, one_smul] using s1 a a⁻¹

-- grp.cosets.order-in-quotient.proof-coset-power-is-the-identity-coset
theorem orderInQuotient (g : G) :
    let x := (g : G ⧸ N)
    (∀ k : ℤ, x ^ k = 1 ↔ g ^ k ∈ N) ∧
    (∀ k : ℕ, 0 < k → (orderOf x = k ↔
      g ^ k ∈ N ∧ ∀ j : ℕ, j < k → 0 < j → g ^ j ∉ N)) ∧
    (orderOf x = 0 ↔ ∀ k : ℕ, 0 < k → g ^ k ∉ N) ∧
    (∀ m : ℤ, g ^ m ∈ N ↔ (orderOf x : ℤ) ∣ m) ∧
    (IsOfFinOrder g → orderOf x ∣ orderOf g) ∧
    (N.FiniteIndex → orderOf x ∣ N.index ∧ g ^ N.index ∈ N) := by
  intro x
  have laws := axiomsDescend N
  have s1 (k : ℤ) : x ^ k = 1 ↔ g ^ k ∈ N := by
    rw [show x ^ k = (↑(g ^ k) : G ⧸ N) from laws.2.2.2.2.1 g k]
    exact laws.2.2.2.2.2.2.2.2.2 _
  have natTest (k : ℕ) : x ^ k = 1 ↔ g ^ k ∈ N := by
    simpa only [zpow_natCast] using s1 k
  -- s2
  have divides (m : ℕ) : orderOf x ∣ m ↔ g ^ m ∈ N :=
    orderOf_dvd_iff_pow_eq_one.trans (natTest m)
  refine ⟨s1, ?_, ?_, fun m => (s1 m).symm.trans orderOf_dvd_iff_zpow_eq_one.symm, ?_, ?_⟩
  · intro k hk
    rw [orderOf_eq_iff hk]
    simp only [← natTest]
  · rw [orderOf_eq_zero_iff']
    simp only [← natTest]
  · -- s3
    intro hg
    apply (divides _).mpr
    rw [pow_orderOf_eq_one]
    exact N.one_mem
  · -- s4
    intro h
    have d : orderOf x ∣ N.index := orderOf_dvd_natCard x
    exact ⟨d, (divides _).mp d⟩

#print axioms axiomsDescend
#print axioms setProduct
#print axioms orderInQuotient

end Arche.Lessons.Cosets.QuotientRoutes
