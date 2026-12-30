import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand2.Machine

universe u
variable {E : Type u}

def fewer (A B : Finset E) : Prop := A.card < B.card

theorem more_than (E : Type u) [DecidableEq E] :
    (∀ A B : Finset E, (A ∩ B).card ≤ A.card ∧ ¬ fewer A (A ∩ B)) ∧
    ¬ (∀ A B : Finset E, fewer A (A ∩ B)) ∧
    ¬ (∀ A B : Finset E, fewer A (A ∩ B) ↔ A ⊆ B) ∧
    (Nonempty E → ¬ (∀ A B : Finset E, fewer A (A ∩ B) ↔ (A ∩ B).Nonempty)) := by
  have h (A B : Finset E) : (A ∩ B).card ≤ A.card :=
    Finset.card_le_card Finset.inter_subset_left
  refine ⟨fun A B => ⟨h A B, (h A B).not_gt⟩, fun hall => (h ∅ ∅).not_gt (hall ∅ ∅),
    fun hall => (h ∅ ∅).not_gt ((hall ∅ ∅).mpr (by simp)), ?_⟩
  rintro ⟨x⟩ hall
  exact (h {x} {x}).not_gt ((hall {x} {x}).mpr (by simp))

def copy (Q : Set E → Set E → Prop) (A B : Set E) : Prop := Q A (A ∩ B)
def Conservative (Q : Set E → Set E → Prop) : Prop := ∀ A B, Q A B ↔ Q A (A ∩ B)
def only (A B : Set E) : Prop := B ⊆ A
def every (A B : Set E) : Prop := A ⊆ B

theorem what_comes_out (E : Type u) :
    (∀ Q : Set E → Set E → Prop, copy (copy Q) = copy Q) ∧
    (∀ Q : Set E → Set E → Prop, copy Q = Q ↔ Conservative Q) ∧
    (∀ A B : Set E, copy only A B) ∧
    copy (@every E) = every ∧ copy (@Eq (Set E)) = every ∧
    (Nonempty E → copy (@only E) ≠ only ∧ (@every E) ≠ Eq ∧
      ¬ (∀ Q R : Set E → Set E → Prop, copy Q = copy R → Q = R)) := by
  have hc : copy (@every E) = every := by
    funext A B
    simp [copy, every, Set.subset_inter_iff]
  have he : copy (@Eq (Set E)) = every := by
    funext A B
    exact propext (eq_comm.trans Set.inter_eq_left)
  have ho (A B : Set E) : copy only A B := Set.inter_subset_left
  refine ⟨?_, ?_, ho, hc, he, ?_⟩
  · intro Q
    funext A B
    simp [copy]
  · intro Q
    exact ⟨fun h A B => iff_of_eq (congrFun (congrFun h.symm A) B),
      fun h => funext fun A => funext fun B => propext (h A B).symm⟩
  · rintro ⟨x⟩
    have ne : (@every E) ≠ Eq := by
      intro h
      have e : every ∅ ({x} : Set E) := Set.empty_subset _
      rw [h] at e
      exact (Set.singleton_nonempty x).ne_empty e.symm
    refine ⟨?_, ne, fun hinj => ne (hinj _ _ (hc.trans he.symm))⟩
    intro h
    have e := ho ∅ {x}
    rw [h] at e
    exact e (Set.mem_singleton x)

end Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand2.Machine
