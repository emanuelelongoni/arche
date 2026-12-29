import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevTopSurgeryNoProcedureTheSuspects1.Decision

def yesClasses {D : Type*} (e : Setoid D) (Z : ℕ → D) (yes : ℕ → Prop) :
    Set (Quotient e) := {q | ∃ k, yes k ∧ Quotient.mk e (Z k) = q}

private theorem finite_test {D C : Type*} [Primcodable D]
    (p : C → D → Prop) (s : Finset C) (h : ∀ i ∈ s, ComputablePred (p i)) :
    ComputablePred (fun d => ∃ i ∈ s, p i d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine (ComputablePred.computable_iff.mpr ⟨fun _ : D => false, Computable.const false, rfl⟩).of_eq ?_
      simp
  | @insert a s ha ih =>
      have h₁ := h a (Finset.mem_insert_self _ _)
      have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      refine (ComputablePred.computable_iff.mpr
        ⟨fun d : D => decide (p a d) || decide (∃ i ∈ s, p i d),
          Primrec.or.to_comp.comp h₁.decide h₂.decide, rfl⟩).of_eq ?_
      intro d
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      simp only [Finset.mem_insert]
      constructor
      · rintro (hp | ⟨i, hi, hp⟩)
        · exact ⟨a, Or.inl rfl, hp⟩
        · exact ⟨i, Or.inr hi, hp⟩
      · rintro ⟨i, rfl | hi, hp⟩
        · exact Or.inl hp
        · exact Or.inr ⟨i, hi, hp⟩

theorem suspects {D : Type*} [Primcodable D] (e : Setoid D)
    (Z : ℕ → D) (hZ : Computable Z) (yes : ℕ → Prop) (hunt : ¬ ComputablePred yes)
    (hfin : (yesClasses e Z yes).Finite)
    (hno : ∀ k, ¬ yes k → Quotient.mk e (Z k) ∉ yesClasses e Z yes) :
    ∃ q ∈ yesClasses e Z yes, ¬ ComputablePred (fun d => Quotient.mk e d = q) := by
  classical
  by_contra hn
  push Not at hn
  have htest := finite_test (fun q d => Quotient.mk e d = q) hfin.toFinset
    (fun q hq => hn q (hfin.mem_toFinset.mp hq))
  have hcomp := htest.decide.comp hZ
  apply hunt
  refine hcomp.computablePred.of_eq ?_
  intro k
  constructor
  · rintro ⟨q, hq, he⟩
    by_contra hneg
    exact hno k hneg (he.symm ▸ hfin.mem_toFinset.mp hq)
  · intro hy
    exact ⟨Quotient.mk e (Z k), hfin.mem_toFinset.mpr ⟨k, hy, rfl⟩, rfl⟩

end Arche.Lessons.Astra.ClaimsDevTopSurgeryNoProcedureTheSuspects1.Decision
