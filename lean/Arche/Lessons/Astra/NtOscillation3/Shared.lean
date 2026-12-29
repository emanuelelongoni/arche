import Mathlib

namespace Arche.Lessons.Astra.NtOscillation3.Shared

noncomputable section
open Complex Set MeasureTheory


def M (x : ℝ) : ℝ := ∑ n ∈ Finset.range (⌊x⌋₊+1), (ArithmeticFunction.moebius n : ℝ)
def g (K x : ℝ) := K * Real.sqrt x - M x
def kernel (f : ℝ → ℝ) (s : ℂ) (x : ℝ) := (f x : ℂ) * (x : ℂ)^(-s-1)
def Conv (f : ℝ → ℝ) (s : ℂ) := IntegrableOn (kernel f s) (Ioi 1)
def G (f : ℝ → ℝ) (s : ℂ) := ∫ x in Ioi (1:ℝ), kernel f s x
end
end Arche.Lessons.Astra.NtOscillation3.Shared
