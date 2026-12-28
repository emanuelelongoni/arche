import Mathlib
open Filter Topology Set Complex MeasureTheory
open scoped Real ContDiff
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Digits

theorem certificate (a b c d : ℤ) (ha : a ∈ Icc (-1) 1) (hb : b ∈ Icc (-1) 1)
    (hc : c ∈ Icc (-1) 1) (_hd : d ∈ Icc (-1) 1) :
    20 = a + 3*b + 9*c + 27*d ↔ a = -1 ∧ b = 1 ∧ c = -1 ∧ d = 1 := by
  simp only [mem_Icc] at *
  omega
end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Digits
