import Arche.Lessons.PGroups.Order16List
import Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Table
open Arche.Lessons.PGroups.Order16List Arche.Lessons.PGroups.Order16Invariants
open Shared
set_option maxHeartbeats 2000000

/-- Numbers of roots of unity of degrees 2, 4 and 8. -/
def row : Label → ℕ × ℕ × ℕ
  | .inl .four => (2,4,8)
  | .inl .threeOne => (4,8,16)
  | .inl .twoTwo => (4,16,16)
  | .inl .twoOneOne => (8,16,16)
  | .inl .ones => (16,16,16)
  | .inr .d8 => (10,12,16)
  | .inr .q16 => (2,12,16)
  | .inr .sd16 => (6,12,16)
  | .inr .m16 => (4,8,16)
  | .inr .by4 => (4,16,16)
  | .inr .shear => (8,16,16)
  | .inr .timesd => (12,16,16)
  | .inr .timesq => (4,16,16)
  | .inr .central => (8,16,16)

def number : Label → ℕ
  | .inl .four => 0
  | .inl .threeOne => 1
  | .inl .twoTwo => 2
  | .inl .twoOneOne => 3
  | .inl .ones => 4
  | .inr .d8 => 5
  | .inr .q16 => 6
  | .inr .sd16 => 7
  | .inr .m16 => 8
  | .inr .by4 => 9
  | .inr .shear => 10
  | .inr .timesd => 11
  | .inr .timesq => 12
  | .inr .central => 13

lemma uniqueNumber : ∀ i j, number i = number j → i = j := by decide +kernel

lemma seven : Nat.card {p : Label × Label // number p.1 < number p.2 ∧ row p.1 = row p.2} = 7 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

lemma left : ∀ i j : Partition, row (.inl i) = row (.inl j) → i = j := by decide +kernel
lemma right : ∀ i j : Model, row (.inr i) = row (.inr j) → i = j ∨
    (i = .by4 ∧ j = .timesq) ∨ (i = .timesq ∧ j = .by4) ∨
    (i = .shear ∧ j = .central) ∨ (i = .central ∧ j = .shear) := by decide +kernel

lemma correct (i : Label) : key (carrier i) = row i := by
  cases i with
  | inl p =>
    cases p <;> unfold carrier Partition.carrier key roots <;>
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] <;> decide +kernel
  | inr m =>
    cases m <;> unfold carrier Model.carrier key roots <;>
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] <;> decide +kernel

end Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Table
