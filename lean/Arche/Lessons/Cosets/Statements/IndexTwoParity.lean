import Mathlib
import Arche.Lessons.Cosets.IndexTwo

namespace Arche.Lessons.Cosets.Statements.IndexTwoParity

open Arche.Lessons.Cosets.IndexTwo (indexTwoParityMap chooseOutside indexTwoProper ParitySign signMinus signsExhaust signsDistinct signMinusSquare indexTwoParityMapOneIff indexTwoParityMapMinusIff indexTwoParityMapKernel indexTwoParityMapSurjective ontoSignKernelIndexByTwoCosets ontoSignIsKernelParity indexTwoSubgroupsEquivOntoParityMaps)

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem indexTwoParityOfList (H : Subgroup G) (idx : H.index = 2) (l : List G) :
    letI := Classical.decPred (fun g : G => g ∉ H)
    l.prod ∈ H ↔ Even (l.countP fun g => decide (g ∉ H)) := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, mul_mem_iff_of_index_two idx, List.countP_cons]
    by_cases ha : a ∈ H
    · simp [ha, ih]
    · simp [ha, ih, Nat.even_add_one]

/-- Source: grp.cosets.index-two-parity. -/
theorem indexTwoParity :
    (∀ (H : Subgroup G), H.index = 2 →
      (∀ a : G, a⁻¹ ∈ H ↔ a ∈ H) ∧
      (∀ a b : G, a * b ∈ H ↔ (a ∈ H ↔ b ∈ H)) ∧
      (∀ l : List G, letI := Classical.decPred (fun g : G => g ∉ H)
        l.prod ∈ H ↔ Even (l.countP fun g => decide (g ∉ H))) ∧
      (∃ f : G →* ParitySign, Function.Surjective f ∧ f.ker = H ∧
        ∀ x, (f x = 1 ↔ x ∈ H) ∧ (f x = signMinus ↔ x ∉ H))) ∧
    (∀ f : G →* ParitySign, Function.Surjective f →
      f.ker.index = 2 ∧ ∃ h : f.ker.index = 2, f = indexTwoParityMap f.ker h) ∧
    (∃ e : {H : Subgroup G // H.index = 2} ≃ {f : G →* ParitySign // Function.Surjective f},
      (∀ H, (e H).val = indexTwoParityMap H.val H.property) ∧
      (∀ f, (e.symm f).val = f.val.ker)) := by
  refine ⟨fun H idx => ?_, fun f onto => ?_, ?_⟩
  · exact ⟨fun a => H.inv_mem_iff, fun _ _ => mul_mem_iff_of_index_two idx,
      indexTwoParityOfList H idx, indexTwoParityMap H idx, indexTwoParityMapSurjective H idx,
      indexTwoParityMapKernel H idx, fun x => ⟨indexTwoParityMapOneIff H idx x,
        indexTwoParityMapMinusIff H idx x⟩⟩
  · exact ⟨ontoSignKernelIndexByTwoCosets f onto, _, ontoSignIsKernelParity f onto⟩
  · exact ⟨indexTwoSubgroupsEquivOntoParityMaps, fun _ => rfl, fun _ => rfl⟩

end Arche.Lessons.Cosets.Statements.IndexTwoParity
