import Arche.Lessons.Astra.AbelianSmithNormalForm2.Layers
import Arche.Lessons.Astra.AbelianSmithNormalForm2.Invariants
import Arche.Lessons.Astra.AbelianSmithNormalForm2.Aligned

namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Conclusions

open Shared Aligned

theorem byLayers : Shared.Unique ∧ (type_of% Layers.classify) ∧ (type_of% Invariants.classify) :=
  ⟨Layers.unique,Layers.classify,Invariants.classify⟩

theorem byRank : Shared.Unique ∧ (type_of% Layers.classify) ∧ (type_of% Invariants.classify) :=
  ⟨Invariants.unique,Layers.classify,Invariants.classify⟩

lemma compare {F : Type*} [AddCommGroup F] {n k : ℕ} (H : AddSubgroup F)
    (h : k ≤ n) (d e : Fin k → ℕ) (a : Data H h d) (b : Data H h e) : d = e := by
  obtain ⟨f⟩ := quotient a
  obtain ⟨g⟩ := quotient b
  let i : Model (n-k) d ≃+ Model (n-k) e :=
    ((AddEquiv.prodComm _ _).trans f.symm).trans (g.trans (AddEquiv.prodComm _ _))
  exact Layers.sortedEqual d e a.1 a.2.1 b.1 b.2.1
    (Layers.readLayers d e a.1 b.1 (fun p _ j => Layers.invariant i p j)).2

theorem independent {F : Type*} [AddCommGroup F] {n k l : ℕ} (H : AddSubgroup F)
    (h : k ≤ n) (h' : l ≤ n) (d : Fin k → ℕ) (e : Fin l → ℕ)
    (a : Data H h d) (b : Data H h' e) :
    (⟨k,d⟩ : Σ r, Fin r → ℕ) = ⟨l,e⟩ := by
  obtain ⟨_,c,_⟩ := a.2.2
  obtain ⟨_,c',_⟩ := b.2.2
  have eq : k = l := by
    simpa using (Module.finrank_eq_card_basis c).symm.trans (Module.finrank_eq_card_basis c')
  cases eq
  rw [compare H h d e a b]

end Arche.Lessons.Astra.AbelianSmithNormalForm2.Conclusions
