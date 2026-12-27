import Arche.Lessons.Astra.LogicQuantifiers1.Shared
namespace Arche.Lessons.Astra.LogicQuantifiers1.Both
open Arche.Lessons.Astra.LogicQuantifiers1.Shared

variable {E : Type*}

def symmQ (Q : Set E → Set E → Prop) := ∀ A B, Q A B ↔ Q B A

def commonOnly (Q : Set E → Set E → Prop) :=
  ∀ A B A' B' : Set E, A ∩ B = A' ∩ B' → (Q A B ↔ Q A' B')

lemma cycle (Q : Set E → Set E → Prop) (h : Conservative Q) :
    (Conservative (flip Q) → commonOnly Q) ∧
    (commonOnly Q → symmQ Q) ∧
    (symmQ Q → Conservative (flip Q)) := by
  refine ⟨fun hr => ?_, fun hc A B => hc _ _ _ _ (Set.inter_comm A B), ?_⟩
  · have diagonal (A B : Set E) : Q A B ↔ Q (A ∩ B) (A ∩ B) := by
      have key : Q A (A ∩ B) ↔ Q ((A ∩ B) ∩ A) (A ∩ B) := hr _ _
      rw [Set.inter_eq_self_of_subset_left Set.inter_subset_left] at key
      exact (h A B).trans key
    intro A B A' B' eq
    rw [diagonal A B, diagonal A' B', eq]
  · intro hs A B
    exact (hs B A).trans ((h A B).trans (hs A _))

theorem both (Q : Set E → Set E → Prop) (h : Conservative Q) :
    (Conservative (flip Q) ↔ symmQ Q) ∧
    (symmQ Q ↔ commonOnly Q) ∧
    (¬ symmQ Q → ¬ Conservative (flip Q)) ∧
    (Nonempty E → Conservative (fun A B : Set E => A ⊆ B) ∧
      ¬ symmQ (fun A B : Set E => A ⊆ B) ∧ ¬ Conservative (fun A B : Set E => B ⊆ A)) := by
  obtain ⟨ac,cb,ba⟩ := cycle Q h
  refine ⟨⟨cb ∘ ac, ba⟩, ⟨ac ∘ ba, cb⟩, mt (cb ∘ ac), ?_⟩
  rintro ⟨x⟩
  have he : Conservative (fun A B : Set E => A ⊆ B) :=
    fun _ _ => ⟨fun sub _ hx => ⟨hx, sub hx⟩, fun sub _ hx => (sub hx).2⟩
  have ns : ¬ symmQ (fun A B : Set E => A ⊆ B) :=
    fun hs => Set.notMem_empty x ((hs ∅ Set.univ).mp (Set.empty_subset _) (Set.mem_univ x))
  obtain ⟨ac',cb',_⟩ := cycle _ he
  exact ⟨he,ns,mt (cb' ∘ ac') ns⟩

end Arche.Lessons.Astra.LogicQuantifiers1.Both
