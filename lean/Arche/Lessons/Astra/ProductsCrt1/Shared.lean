import Mathlib

namespace Arche.Lessons.Astra.ProductsCrt1.Shared

abbrev C (n : ℕ) := Multiplicative (ZMod n)

def Classification {m : ℕ} (G : Fin m → Type*) [∀ i, Group (G i)] : Prop :=
  (IsCyclic (∀ i, G i) ↔ (∀ i, IsCyclic (G i)) ∧
    Pairwise (fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))) ∧
  (IsCyclic (∀ i, G i) → Nonempty ((∀ i, G i) ≃* C (∏ i, Nat.card (G i))))

lemma classify {m : ℕ} (G : Fin m → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (criterion : IsCyclic (∀ i, G i) ↔ (∀ i, IsCyclic (G i)) ∧
      Pairwise (fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))) :
    Classification G := by
  refine ⟨criterion, fun h => ?_⟩
  let := h
  exact ⟨mulEquivOfCyclicCardEq (Nat.card_pi.trans (Nat.card_zmod _).symm)⟩

def Special {m : ℕ} (n : Fin m → ℕ) : Prop :=
  (IsCyclic (∀ i, C (n i)) ↔ Pairwise (fun i j => Nat.Coprime (n i) (n j))) ∧
  (Pairwise (fun i j => Nat.Coprime (n i) (n j)) →
    Nonempty ((∀ i, C (n i)) ≃* C (∏ i, n i)))

lemma specialize {m : ℕ} (n : Fin m → ℕ)
    (result : Classification (fun i => C (n i))) : Special n := by
  have card (i) : Nat.card (C (n i)) = n i := Nat.card_zmod _
  have cyc : ∀ i, IsCyclic (C (n i)) := fun _ => inferInstance
  obtain ⟨iff', iso⟩ := result
  simp only [card, cyc, implies_true, true_and] at iff'
  rw [show (∏ i, Nat.card (C (n i))) = ∏ i, n i from Finset.prod_congr rfl fun i _ => card i] at iso
  exact ⟨iff', fun hp => iso (iff'.mpr hp)⟩

end Arche.Lessons.Astra.ProductsCrt1.Shared
