import Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Shared
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Counts

open Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Shared

set_option maxHeartbeats 4000000

def Data (G : Type) [Group G] (c q : ℕ) : Prop :=
  (∀ x : G, x^4 = 1) ∧ Nat.card G = 16 ∧ Nat.card {x : G // x^2 = 1} = 4 ∧
  Nat.card {p : G × G // p.1*p.2 = p.2*p.1} = c ∧
  Nat.card {p : G × G // p.1^4 = 1 ∧ p.2^2 = p.1^2 ∧ p.2*p.1 = p.1⁻¹*p.2} = q

lemma dataP : Data P 256 16 := by
  unfold Data
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

lemma dataQ : Data Q 160 16 := by
  unfold Data
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

lemma dataR : Data R 160 112 := by
  unfold Data
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Counts
