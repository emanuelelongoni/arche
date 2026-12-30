import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals2.Relations

universe u
variable {E : Type u}

def Conservative (Q : Set E → Set E → Prop) : Prop := ∀ A B, Q A B ↔ Q A (A ∩ B)

def Both (Q : Set E → Set E → Prop) : Prop := Conservative Q ∧ Conservative (flip Q)

lemma middle {Q : Set E → Set E → Prop} (h : Both Q) (A B : Set E) :
    Q A B ↔ Q (A ∩ B) (A ∩ B) := by
  refine (h.1 A B).trans ?_
  simpa [flip, Set.inter_assoc, Set.inter_comm, Set.inter_left_comm] using h.2 (A ∩ B) A

theorem reverse_fails {Q : Set E → Set E → Prop} (h : Conservative Q)
    {A B : Set E} (hab : Q A B) (hba : ¬ Q B A) : ¬ Conservative (flip Q) := by
  intro hr
  apply hba
  rw [middle ⟨h, hr⟩ B A, Set.inter_comm B A]
  exact (middle ⟨h, hr⟩ A B).mp hab

lemma depends (P : Set E → Prop) : Both (fun A B => P (A ∩ B)) := by
  constructor <;> intro A B <;>
    simp [flip, Set.inter_comm]

theorem symmetric (E : Type u) :
    Both (fun A B : Set E => 3 ≤ (A ∩ B).encard) ∧
    Both (fun A B : Set E => A ∩ B = ∅) ∧
    ¬ Both (fun A B : Set (Fin 4) => (A \ B).encard = 3) ∧
    ¬ Both (fun A B : Set (Fin 4) => (A \ B).encard < (A ∩ B).encard) := by
  let A : Set (Fin 4) := {0, 1, 2, 3}
  let B : Set (Fin 4) := {0}
  have sub : B ⊆ A := by simp [A, B]
  have cut : A ∩ B = B := Set.inter_eq_right.mpr sub
  have rest : A \ B = {1, 2, 3} := by
    ext x
    simp [A, B]
  have three : (A \ B).encard = 3 := by
    rw [rest, Set.encard_insert_of_notMem (by simp), Set.encard_insert_of_notMem (by simp),
      Set.encard_singleton]
    norm_num
  refine ⟨depends (fun S => 3 ≤ S.encard), depends (fun S => S = ∅), ?_, ?_⟩
  · intro h
    have e := (middle h A B).mp three
    simp at e
  · intro h
    have e := middle h A B
    rw [three, cut] at e
    norm_num [B] at e

end Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals2.Relations
