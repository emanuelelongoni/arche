import Arche.Lessons.GroupProofs.ProductsSemidirect1.CommutationPowers
import Arche.Lessons.Products.SemidirectProducts

/-! Multiplying in the form `a ^ i * b ^ j` under the rule `b a b⁻¹ = a ^ t`. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect1.CommutationProduct

open Arche.Lessons.Products.SemidirectProducts

/-- Only the middle pair `b ^ j * a ^ k` is out of order. -/
theorem product {G : Type*} [Group G] {a b : G} {t : ℤ} (h : b * a * b⁻¹ = a ^ t)
    (i k l : ℤ) (j : ℕ) :
    a ^ i * b ^ j * (a ^ k * b ^ l) = a ^ (i + k * t ^ j) * b ^ (j + l) :=
  calc a ^ i * b ^ j * (a ^ k * b ^ l) = a ^ i * (b ^ j * a ^ k) * b ^ l := by
        simp only [mul_assoc]
    _ = a ^ i * (a ^ (k * t ^ j) * b ^ j) * b ^ l := by
        rw [(CommutationPowers.conjugateRepeatedly h).move_form]
    _ = a ^ (i + k * t ^ j) * b ^ (j + l) := by
        rw [zpow_add, zpow_add, zpow_natCast]; simp only [mul_assoc]

section Cyclic
variable (n m : ℕ) [NeZero m] (t : ℤ) (ht : (t : ZMod n) ^ m = 1)

/-- The pair `(x, j)` in `C_n ⋊_t C_m`. -/
abbrev pair (x : ZMod n) (j : ZMod m) : ResidueTwistProduct m (t : ZMod n) ht :=
  residueTwistPair m (t : ZMod n) ht x j

theorem pair_first_zpow (i : ℤ) : pair n m t ht 1 0 ^ i = pair n m t ht i 0 := by
  change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod n)) :
    ResidueTwistProduct m (t : ZMod n) ht) ^ i = SemidirectProduct.inl (Multiplicative.ofAdd (i : ZMod n))
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_one]

theorem pair_second_pow (j : ℕ) : pair n m t ht 0 1 ^ j = pair n m t ht 0 j := by
  change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod m)) :
    ResidueTwistProduct m (t : ZMod n) ht) ^ j = SemidirectProduct.inr (Multiplicative.ofAdd (j : ZMod m))
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one]

/-- `â ^ i * b̂ ^ j` is the pair `(i, j)`. -/
theorem pair_eq (i : ℤ) (j : ℕ) :
    pair n m t ht 1 0 ^ i * pair n m t ht 0 1 ^ j = pair n m t ht i j := by
  rw [pair_first_zpow, pair_second_pow, residueTwistPairMul, mul_zero, add_zero, zero_add]

end Cyclic

/-- Certifies `grp.products.commutation-rule-product.proof-move-b-to-the-right`: the product
formula, and in `C_n ⋊_t C_m` the identification of `â ^ i * b̂ ^ j` with the pair `(i, j)` together
with the multiplication of pairs by the same rule. -/
theorem moveBToTheRight :
    (∀ {G : Type*} [Group G] (a b : G) (t : ℤ), b * a * b⁻¹ = a ^ t → ∀ (i k l : ℤ) (j : ℕ),
      a ^ i * b ^ j * (a ^ k * b ^ l) = a ^ (i + k * t ^ j) * b ^ (j + l)) ∧
    ∀ (n m : ℕ) [NeZero m] (t : ℤ) (ht : (t : ZMod n) ^ m = 1),
      (∀ (i : ℤ) (j : ℕ), pair n m t ht 1 0 ^ i * pair n m t ht 0 1 ^ j = pair n m t ht i j) ∧
      ∀ (i k : ℤ) (j l : ℕ), pair n m t ht i j * pair n m t ht k l =
        pair n m t ht ((i + k * t ^ j : ℤ) : ZMod n) ((j + l : ℕ) : ZMod m) := by
  refine ⟨fun a b t h => product h, fun n m _ t ht => ⟨pair_eq n m t ht, fun i k j l => ?_⟩⟩
  have rule : pair n m t ht 0 1 * pair n m t ht 1 0 * (pair n m t ht 0 1)⁻¹ =
      pair n m t ht 1 0 ^ t := by
    rw [mul_inv_eq_iff_eq_mul]
    have := pair_eq n m t ht t 1
    rw [pow_one] at this
    rw [this, residueTwistPairMul]
    have hm : (t : ZMod n) ^ (1 : ZMod m).val = t := by
      rcases Nat.eq_or_lt_of_le (NeZero.one_le (n := m)) with h1 | h1
      · subst h1; rw [show (t : ZMod n) = 1 by rwa [pow_one] at ht, one_pow]
      · have : Fact (1 < m) := ⟨h1⟩
        rw [ZMod.val_one, pow_one]
    rw [hm, mul_one, zero_add, add_zero, Nat.cast_one]
  have := product rule i k l j
  rw [← Nat.cast_add, zpow_natCast, zpow_natCast, pair_eq, pair_eq, pair_eq] at this
  exact this

end Arche.Lessons.GroupProofs.ProductsSemidirect1.CommutationProduct
