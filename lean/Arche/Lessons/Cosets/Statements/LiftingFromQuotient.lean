import Mathlib
import Arche.Lessons.Cosets.QuotientGroup

namespace Arche.Lessons.Cosets.Statements.LiftingFromQuotient

open Arche.Lessons.Cosets.QuotientGroup (generateByLiftingGeneratorsAndKernel periodicByLiftingPowerToKernel quotientOrderTimesOrderOfPower finiteGenerationLiftsFromQuotient)

open Subgroup

variable {G : Type*} [Group G]

private theorem quotientNatPowerOneIff (N : Subgroup G) [N.Normal] (g : G) (k : ℕ) :
    (g : G ⧸ N) ^ k = 1 ↔ g ^ k ∈ N := by
  rw [← QuotientGroup.mk_pow]
  exact QuotientGroup.eq_one_iff _

private theorem quotientOrderDividesOriginalByPower (N : Subgroup G) [N.Normal] (g : G) :
    orderOf (g : G ⧸ N) ∣ orderOf g :=
  orderOf_map_dvd (QuotientGroup.mk' N) g

/-- Source: grp.cosets.lifting-from-quotient. -/
theorem liftingFromQuotient :
    (∀ H : Subgroup G, Finite H → Finite (G ⧸ H) →
      Finite G ∧ Nat.card G = Nat.card H * H.index) ∧
    (∀ (N : Subgroup G) [N.Normal],
      (Finite N → Finite (G ⧸ N) → Finite G ∧ Nat.card G = Nat.card N * Nat.card (G ⧸ N)) ∧
      (∀ S T : Set G, closure S = N → closure (QuotientGroup.mk' N '' T) = ⊤ →
        closure (S ∪ T) = ⊤) ∧
      (Group.FG N → Group.FG (G ⧸ N) → Group.FG G) ∧
      ((∀ n : N, IsOfFinOrder n) → (∀ q : G ⧸ N, IsOfFinOrder q) → ∀ g : G, IsOfFinOrder g) ∧
      (∀ g : G, IsOfFinOrder (g : G ⧸ N) → IsOfFinOrder g →
        let k := orderOf (g : G ⧸ N)
        g ^ k ∈ N ∧ orderOf g = k * orderOf (g ^ k))) := by
  have size (H : Subgroup G) (h : Finite H) (i : Finite (G ⧸ H)) :
      Finite G ∧ Nat.card G = Nat.card H * H.index := by
    let := h
    let := i
    exact ⟨Finite.of_equiv _ H.groupEquivQuotientProdSubgroup.symm, H.card_mul_index.symm⟩
  refine ⟨size, fun N _ => ⟨size N, generateByLiftingGeneratorsAndKernel N, ?_,
    periodicByLiftingPowerToKernel N, fun g h _ => quotientOrderTimesOrderOfPower N g h⟩⟩
  intro hN hQ
  let := hN
  let := hQ
  exact finiteGenerationLiftsFromQuotient N

end Arche.Lessons.Cosets.Statements.LiftingFromQuotient
