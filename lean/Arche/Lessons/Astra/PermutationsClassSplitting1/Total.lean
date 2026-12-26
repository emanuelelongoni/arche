import Arche.Lessons.Astra.PermutationsClassSplitting1.Parts
import Arche.Lessons.Astra.PermutationsClassSplitting1.Count
import Arche.Lessons.Astra.PermutationsClassSplitting1.Numerals


namespace Arche.Lessons.Astra.PermutationsClassSplitting1.Total

open Equiv Equiv.Perm Equiv.Perm.OnCycleFactors
open Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.Permutations.ClassSplitting
variable {n : ℕ}

open Parts
noncomputable def evenTypes (n : ℕ) :=
  Nat.card {p : Nat.Partition n // Even (p.parts.filter Even).card}
noncomputable def oddTypes (n : ℕ) :=
  Nat.card {p : Nat.Partition n // good p.parts}

lemma changeCount (n : ℕ) (f : Multiset ℕ → Prop) (g : Nat.Partition n → Prop)
    (link : ∀ m : Types n, f m.val ↔ g (pad m)) :
    Nat.card {m : Multiset ℕ // (m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) ∧ f m} =
    Nat.card {p : Nat.Partition n // g p} := by
  apply Nat.card_congr
  exact (Equiv.subtypeSubtypeEquivSubtypeInter (fun m : Multiset ℕ => m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a)
    f).symm.trans ((partitions n).subtypeEquiv link)

lemma en (n : ℕ) : Shared.e n = evenTypes n := by
  apply changeCount n (fun m => Even (m.sum + m.card)) (fun p => Even (p.parts.filter Even).card)
  intro m
  change Even (m.val.sum + m.val.card) ↔ Even ((fill n m.val).filter Even).card
  rw [Count.parity,fill,Multiset.filter_add,Multiset.filter_eq_nil.mpr
    (show ∀ x ∈ Multiset.replicate (n - m.val.sum) 1, ¬ Even x from fun x h => by
      rw [Multiset.eq_of_mem_replicate h]; decide),add_zero]

lemma dn (n : ℕ) : Shared.d n = oddTypes n :=
  changeCount n (DistinctOdd n) (fun p => good p.parts) (fun m => (criterion m.property.2).symm)

lemma total (n : ℕ) (hn : 2 ≤ n) : Nat.card (ConjClasses (A n)) = evenTypes n + oddTypes n := by
  rw [← en,← dn]
  exact Count.general n hn

theorem certificate :
    (∀ n, 2 ≤ n → Nat.card (ConjClasses (A n)) = evenTypes n + oddTypes n) ∧
    ∀ i : Fin 7, evenTypes (i.val+2) = (![1,2,3,4,6,8,12] : Fin 7 → ℕ) i ∧
      oddTypes (i.val+2) = (![0,1,1,1,1,1,2] : Fin 7 → ℕ) i ∧
      Nat.card (ConjClasses (A (i.val+2))) = (![1,3,4,5,7,9,14] : Fin 7 → ℕ) i := by
  refine ⟨total,fun i => ?_⟩
  rw [total _ (by omega),← en,← dn]
  exact Numerals.numerals i

end Arche.Lessons.Astra.PermutationsClassSplitting1.Total
