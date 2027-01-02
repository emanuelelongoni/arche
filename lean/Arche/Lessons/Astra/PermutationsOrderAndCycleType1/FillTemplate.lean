import Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Fibres
import Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Template
import Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Special

namespace Arche.Lessons.Astra.PermutationsOrderAndCycleType1.FillTemplate
open Shared Fibres

def Formula : Prop := ∀ (n : ℕ) (m : Fin n → ℕ),
    (∑ i, (i.val+1) * m i) = n →
    number m = n.factorial / (∏ i : Fin n, (i.val+1)^(m i) * (m i).factorial)

lemma divide {n : ℕ} (m : Fin n → ℕ)
    (eq : n.factorial = number m * (∏ i : Fin n, (i.val+1)^(m i) * (m i).factorial)) :
    number m = n.factorial / (∏ i : Fin n, (i.val+1)^(m i) * (m i).factorial) := by
  rw [eq,Nat.mul_div_cancel]
  exact Finset.prod_pos fun i _ => Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (Nat.factorial_pos _)

theorem formula : Formula := by
  intro n m h
  have hc : Fintype.card (Slot m) = n := by
    simpa [Slot,Fintype.card_sigma,ZMod.card,mul_comm] using h
  have e : Slot m ≃ Fin n := Fintype.equivOfCardEq (by rw [hc,Fintype.card_fin])
  have count : Nat.card (Fill m) = n.factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_equiv e,hc]
  apply divide
  exact count.symm.trans ((Fibres.all m).trans (congrArg (number m * ·) (Template.card n m)))

theorem certificate : Formula ∧ Special.Cases := ⟨formula, Special.cases_of_formula formula⟩
end Arche.Lessons.Astra.PermutationsOrderAndCycleType1.FillTemplate
