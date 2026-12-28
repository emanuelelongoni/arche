import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Powers of conjugates and of commuting elements

The integer-power identity for conjugates, and two proofs that powers of commuting elements commute.
The group is arbitrary and the exponents are all integers.
-/

namespace Arche.Lessons.GroupProofs.Foundations.CommutingPairs

variable {G : Type*} [Group G]

/-- `grp.foundations.conjugate-power.proof-cancel-inner-factors`: induction on a nonnegative
exponent, cancelling the middle `x⁻¹ x`, then inverses for a negative exponent. -/
theorem conjugate_zpow (x g : G) (k : ℤ) : (x * g * x⁻¹) ^ k = x * g ^ k * x⁻¹ := by
  have nonneg : ∀ n : ℕ, (x * g * x⁻¹) ^ n = x * g ^ n * x⁻¹ := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, mul_inv_cancel]
    | succ n ih =>
      calc (x * g * x⁻¹) ^ (n + 1) = x * g ^ n * x⁻¹ * (x * g * x⁻¹) := by rw [pow_succ, ih]
        _ = x * g ^ n * (x⁻¹ * x) * g * x⁻¹ := by simp only [mul_assoc]
        _ = x * (g ^ n * g) * x⁻¹ := by rw [inv_mul_cancel, mul_one, mul_assoc x]
        _ = x * g ^ (n + 1) * x⁻¹ := by rw [pow_succ]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, nonneg]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, nonneg]
    rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

/-- The claim of `grp.foundations.commuting-powers`: statements 1 and 2, for all integers. -/
def PowersCommute (G : Type*) [Group G] : Prop :=
  ∀ a b : G, a * b = b * a →
    (∀ m n : ℤ, a ^ m * b ^ n = b ^ n * a ^ m) ∧ ∀ n : ℤ, (a * b) ^ n = a ^ n * b ^ n

/-- Step 1 of Proof A: move `a` past the copies of `b` one at a time. -/
theorem move_past_powers (a b : G) (h : a * b = b * a) (n : ℤ) : a * b ^ n = b ^ n * a := by
  have nonneg : ∀ k : ℕ, a * b ^ k = b ^ k * a := by
    intro k
    induction k with
    | zero => rw [pow_zero, mul_one, one_mul]
    | succ k ih =>
      calc a * b ^ (k + 1) = a * b ^ k * b := by rw [pow_succ, mul_assoc]
        _ = b ^ k * a * b := by rw [ih]
        _ = b ^ k * (a * b) := mul_assoc _ _ _
        _ = b ^ k * (b * a) := by rw [h]
        _ = b ^ (k + 1) * a := by rw [pow_succ, mul_assoc]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, nonneg]
  · rw [zpow_neg, zpow_natCast]
    have both : (b ^ k)⁻¹ * (a * b ^ k) * (b ^ k)⁻¹ = (b ^ k)⁻¹ * (b ^ k * a) * (b ^ k)⁻¹ := by
      rw [nonneg]
    have l : (b ^ k)⁻¹ * (a * b ^ k) * (b ^ k)⁻¹ = (b ^ k)⁻¹ * a := by
      rw [mul_assoc, mul_assoc a, mul_inv_cancel, mul_one]
    have r : (b ^ k)⁻¹ * (b ^ k * a) * (b ^ k)⁻¹ = a * (b ^ k)⁻¹ := by
      rw [← mul_assoc (b ^ k)⁻¹, inv_mul_cancel, one_mul]
    rw [l, r] at both
    exact both.symm

/-- `grp.foundations.commuting-powers.proof-move-one-factor-at-a-time`: Step 1 for the pair `a, b`,
then Step 1 again for the commuting pair `bⁿ, a`. Statement 2 is the cited law of exponents. -/
theorem powers_commute_by_moving : PowersCommute G := by
  intro a b h
  refine ⟨fun m n => ?_, fun n => (show Commute a b from h).mul_zpow n⟩
  have step1 : b ^ n * a = a * b ^ n := (move_past_powers a b h n).symm
  exact (move_past_powers (b ^ n) a step1 m).symm

/-- `ab = ba` if and only if conjugation by `a` fixes `b`. -/
theorem commute_iff_conjugate_fixed (a b : G) : a * b = b * a ↔ a * b * a⁻¹ = b := by
  constructor
  · intro h
    rw [h, mul_assoc, mul_inv_cancel, mul_one]
  · intro h
    have h' : a * b * a⁻¹ * a = b * a := by rw [h]
    rwa [mul_assoc (a * b), inv_mul_cancel, mul_one] at h'

/-- `grp.foundations.commuting-powers.proof-conjugation-fixes-powers`: conjugation by `a` fixes `b`,
hence `bⁿ`; then conjugation by `bⁿ` fixes `a`, hence `aᵐ`. Statement 2 is the cited law of
exponents. -/
theorem powers_commute_by_conjugation : PowersCommute G := by
  intro a b h
  refine ⟨fun m n => ?_, fun n => (show Commute a b from h).mul_zpow n⟩
  have fixed : a * b ^ n * a⁻¹ = b ^ n := by
    rw [← conjugate_zpow, (commute_iff_conjugate_fixed a b).1 h]
  have hc : b ^ n * a = a * b ^ n := ((commute_iff_conjugate_fixed a (b ^ n)).2 fixed).symm
  have fixed' : b ^ n * a ^ m * (b ^ n)⁻¹ = a ^ m := by
    rw [← conjugate_zpow, (commute_iff_conjugate_fixed (b ^ n) a).1 hc]
  exact ((commute_iff_conjugate_fixed (b ^ n) (a ^ m)).2 fixed').symm

end Arche.Lessons.GroupProofs.Foundations.CommutingPairs
