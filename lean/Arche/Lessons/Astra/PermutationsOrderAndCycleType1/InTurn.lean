import Arche.Lessons.Astra.PermutationsOrderAndCycleType1.FillTemplate
import Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Successive

namespace Arche.Lessons.Astra.PermutationsOrderAndCycleType1.InTurn
open Shared Fibres

variable {n : ℕ} (m : Fin n → ℕ)
abbrev Index := Σ i : Fin n, Fin (m i)
abbrev len (i : Index m) := i.1.val

def regroup : Successive.Slots (len m) ≃ Slot m where
  toFun x := ⟨x.1.1,x.1.2,x.2⟩
  invFun x := ⟨⟨x.1,x.2.1⟩,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def lists : {e : Fill m // Root e} ≃ Successive.Filling (len m) (Fin n) where
  toFun e := ⟨(regroup m).trans e.val, fun i j => e.property i.1 i.2 j⟩
  invFun e := ⟨(regroup m).symm.trans e.val, fun i j k => e.property ⟨i,j⟩ k⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem formula : FillTemplate.Formula := by
  intro n m h
  have hh : Fintype.card (Fin n) = ∑ i : Index m, (len m i + 1) := by
    rw [Fintype.sum_sigma]
    simpa [len,mul_comm] using h.symm
  have hp : (∏ i : Index m, (len m i + 1)) = ∏ i : Fin n, (i.val+1)^(m i) := by
    rw [Fintype.prod_sigma]
    simp [len]
  have count : Nat.card (Successive.Filling (len m) (Fin n)) *
      (∏ i : Index m, (len m i + 1)) = n.factorial := by
    simpa only [Fintype.card_fin] using Successive.card (len m) hh
  have fiber := normCard m (fun d => Template.reindex m d.val d.property)
  rw [← Nat.card_congr (lists m),fiber,hp] at count
  apply FillTemplate.divide
  rw [← count,Finset.prod_mul_distrib,mul_assoc,mul_comm (∏ i, (m i).factorial)]

theorem certificate : FillTemplate.Formula ∧ Special.Cases :=
  ⟨formula, Special.cases_of_formula formula⟩
end Arche.Lessons.Astra.PermutationsOrderAndCycleType1.InTurn
