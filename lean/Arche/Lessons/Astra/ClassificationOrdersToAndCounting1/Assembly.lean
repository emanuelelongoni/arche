import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.More
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Verify
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.PrimeRows
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Small
import Mathlib
namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Assembly
open Shared
theorem certificate :
    [gnu 16,gnu 17,gnu 18,gnu 19,gnu 20,gnu 21,gnu 22,gnu 23,gnu 24,gnu 25,gnu 26,gnu 27,gnu 28,gnu 29,gnu 30,gnu 31] =
      [14,1,5,1,5,2,2,1,15,2,2,5,4,1,4,1] ∧
    (∑ i : Fin 16, gnu (16+i.val)) = 65 ∧
    (∑ i : Fin 15, gnu (i.val+1)) = 28 ∧
    (∑ i : Fin 31, gnu (i.val+1)) = 93 := by
  have h16 : gnu 16 = 14 := Verify.count 16 (by decide)
  have h24 : gnu 24 = 15 := Verify.count 24 (by decide)
  obtain ⟨h17,h19,h21,h22,h23,h25,h26,h29,h31⟩ := PrimeRows.counts
  have rows (i : Fin 16) : gnu (16+i.val) = ![14,1,5,1,5,2,2,1,15,2,2,5,4,1,4,1] i := by
    fin_cases i
    · exact h16
    · exact h17
    · exact More.eighteen
    · exact h19
    · exact More.twenty
    · exact h21
    · exact h22
    · exact h23
    · exact h24
    · exact h25
    · exact h26
    · exact More.twentySeven
    · exact More.twentyEight
    · exact h29
    · exact More.thirty
    · exact h31
  have sum : (∑ i : Fin 16, gnu (16+i.val)) = 65 := by
    simp_rw [rows]
    decide +kernel
  refine ⟨by rw [h16,h17,More.eighteen,h19,More.twenty,h21,h22,h23,h24,h25,h26,More.twentySeven,More.twentyEight,h29,More.thirty,h31], sum, Small.counts.2.2, ?_⟩
  change (∑ i : Fin (15+16),gnu (i.val+1)) = 93
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  simp_rw [show ∀ i : ℕ, 15+i+1=16+i from fun i => by omega]
  rw [Small.counts.2.2, sum]
end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Assembly
