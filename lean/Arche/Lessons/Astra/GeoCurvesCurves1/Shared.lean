import Mathlib
import Arche.Lessons.EntirePaths.ResiduePaths
import Arche.Lessons.PlaneFlows.Shared
import Arche.Lessons.SecondProofs.JordanWells

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.EntirePaths.ResiduePaths Arche.Lessons.SecondProofs.Curves

variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

def xdy (γ : ℝ → ℂ) (a b : ℝ) :=
  ∫ t in a..b, (γ t).re * (deriv γ t).im

def ydx (γ : ℝ → ℂ) (a b : ℝ) :=
  ∫ t in a..b, (γ t).im * (deriv γ t).re

def detInt (γ : ℝ → ℂ) (a b : ℝ) :=
  ∫ t in a..b, (γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re

/-- A point in the interior of a smooth interval, with nonzero velocity. -/
def RegularAt (γ : ℝ → ℂ) (a b τ : ℝ) : Prop :=
  (∃ u v, Icc u v ⊆ Icc a b ∧ τ ∈ Ioo u v ∧ ContDiffOn ℝ 1 γ (Icc u v)) ∧
  deriv γ τ ≠ 0

def side (γ : ℝ → ℂ) (τ h : ℝ) := γ τ + I * h * deriv γ τ

/-- A singleton interval meets even the piecewise smooth definition, with one
closed piece. The injectivity hypothesis on the half-open interval says nothing. -/
theorem pointPath :
    Closed (fun _ => 0) 0 0 ∧ InjOn (fun _ : ℝ => (0 : ℂ)) (Ico 0 0) ∧
    ¬ ∃ t, RegularAt (fun _ => 0) 0 0 t := by
  refine ⟨⟨continuousOn_const, rfl, 1, fun _ => 0, monotone_const, rfl, rfl,
    fun _ _ => contDiffOn_const⟩, by simp, ?_⟩
  rintro ⟨t, -, ht⟩
  simp at ht
end
end Arche.Lessons.Astra.GeoCurvesCurves1.Shared

