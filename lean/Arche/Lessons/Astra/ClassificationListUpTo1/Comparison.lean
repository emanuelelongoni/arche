import Arche.Lessons.Astra.ClassificationListUpTo1.Assembly
import Arche.Lessons.Astra.ClassificationListUpTo1.Powers


namespace Arche.Lessons.Astra.ClassificationListUpTo1.Comparison

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup
open Shared Arche.Lessons.Astra.ZooPlan1.Statistics

variable {G : Type*} {H : Type*} [Group G] [Group H] [Finite G] [Finite H]

lemma pair (g : Nat.card G ≤ 15) (h : Nat.card H ≤ 15) (n : Nat.card G = Nat.card H)
    (r : row G = row H) : Nonempty (G ≃* H) := by
  obtain ⟨i,⟨e⟩⟩ := Cover.cover g
  obtain ⟨j,⟨f⟩⟩ := Cover.cover h
  rw [transfer e,transfer f] at r
  rw [Nat.card_congr e.toEquiv,Nat.card_congr f.toEquiv] at n
  obtain rfl := Rows.distinguish n r
  exact ⟨e.trans f.symm⟩

lemma allCounts (g : Nat.card G ≤ 15) (h : Nat.card H ≤ 15)
    (eq : ∀ n, count G n = count H n) : Nonempty (G ≃* H) := by
  have n := Powers.same eq 0
  simp only [pow_zero,Nat.card_subtype_true] at n
  exact pair g h n (compareRows eq)

theorem certificate :
    (∀ i j, i ≠ j → Nat.card (M i) = Nat.card (M j) → ∃ k, count (M i) k ≠ count (M j) k) ∧
    (∀ (G : Type*) (H : Type*) [Group G] [Group H] [Finite G] [Finite H],
      Nat.card G ≤ 15 → Nat.card H ≤ 15 →
      ((∀ k, count G k = count H k) → Nonempty (G ≃* H)) ∧
      (Nat.card G = Nat.card H → largest G = largest H → count G 2 = count H 2 →
        Nonempty (G ≃* H))) ∧
    Nat.card X = 16 ∧ Nat.card Y = 16 ∧ ¬ Nonempty (X ≃* Y) ∧
    ∀ k, count X k = values k ∧ count Y k = values k :=
  ⟨Rows.certificate,fun _ _ _ _ _ _ g h => ⟨allCounts g h,fun n a b => pair g h n (Prod.ext a b)⟩,
    Arche.Lessons.Astra.ZooPlan1.Statistics.certificate.{0,0}.2⟩

end Arche.Lessons.Astra.ClassificationListUpTo1.Comparison
