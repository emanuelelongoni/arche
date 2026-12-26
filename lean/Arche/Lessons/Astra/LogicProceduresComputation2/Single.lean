import Arche.Lessons.Undecidable.Halting

namespace Arche.Lessons.Astra.LogicProceduresComputation2.Single

open Arche.Lessons.Undecidable Halting Universal

open Classical in
noncomputable def answer (e : ℕ) : ℕ := if K e then 1 else 0

/-- An index for a total computable number-valued function. -/
def prints (i : ℕ) (f : ℕ → ℕ) : Prop := ∀ x, φ i x = Part.some (f x)

theorem certificate :
    (∃ i j : ℕ, prints i (fun _ => 1) ∧ prints j (fun _ => 0) ∧
      ∀ e, φ i e = Part.some (answer e) ∨ φ j e = Part.some (answer e)) ∧
    (∀ N : ℕ,
      ({e | K e} ∩ Set.Iic N).Finite ∧ DecSet ({e | K e} ∩ Set.Iic N) ∧
      ∃ (f : ℕ → ℕ) (i : ℕ), Computable f ∧ prints i f ∧ ∀ e ≤ N, f e = answer e) ∧
    ¬ ∃ i : ℕ, ∀ N : ℕ, ∀ e ≤ N, φ i e = Part.some (answer e) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := indexOfPart (Computable.const 1).partrec
    obtain ⟨j,hj⟩ := indexOfPart (Computable.const 0).partrec
    refine ⟨i,j,fun x => congrFun hi x,fun x => congrFun hj x,fun e => ?_⟩
    by_cases h : K e
    · exact .inl (by rw [answer,ite_eq_left h]; exact congrFun hi e)
    · exact .inr (by rw [answer,ite_eq_right h]; exact congrFun hj e)
  · intro N
    let A := {e | K e} ∩ Set.Iic N
    have fin : A.Finite := (Set.finite_Iic N).subset Set.inter_subset_right
    have dec := finiteDec A fin
    let f : ℕ → ℕ := fun x => if x ∈ A then 1 else 0
    have cf : Computable f := ComputablePred.ite (Computable.const 1) (Computable.const 0) dec
    obtain ⟨i,hi⟩ := indexOfPart cf.partrec
    refine ⟨fin, dec, f, i, cf, fun x => congrFun hi x, ?_⟩
    intro e he
    simp [f,A,answer,he]
  · rintro ⟨i,hi⟩
    have ha : Computable answer := by
      have h := universal.comp (Computable.const i) Computable.id
      exact h.of_eq fun e => hi e e le_rfl
    apply diagonal
    apply Computable.computablePred
    apply (Primrec.eq.decide.to_comp.comp ha (Computable.const 1)).of_eq
    intro e
    by_cases h : K e <;> simp [answer,h]

end Arche.Lessons.Astra.LogicProceduresComputation2.Single
