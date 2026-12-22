import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.NormNum.Prime

namespace Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check03

def row (n p : ℕ) : Prop :=
  n.minFac = p ∧ ∀ {G : Type*} [Group G] [Finite G], Nat.card G = n →
    ∀ H : Subgroup G, H.index = p → H.Normal

lemma applyRow {n p : ℕ} (e : n.minFac = p) : row n p :=
  ⟨e, fun card _ idx => Subgroup.normal_of_index_eq_minFac_card (by rw [card, idx, e])⟩

theorem certificate : row 15 3 ∧ row 21 3 ∧ row 30 2 ∧ row 77 7 ∧ row 1001 7 ∧ row 625 5 :=
  ⟨applyRow (by norm_num), applyRow (by norm_num), applyRow (by norm_num), applyRow (by norm_num), applyRow (by norm_num), applyRow (by norm_num)⟩

#print axioms certificate
end Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check03
