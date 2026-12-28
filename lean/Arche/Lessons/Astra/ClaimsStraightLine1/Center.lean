import Arche.Lessons.Statistics.SteinParadox
import Mathlib.Probability.Distributions.Gaussian.Multivariate

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Center

open MeasureTheory ProbabilityTheory WithLp
open Arche.Lessons.Statistics.SteinParadox
open scoped InnerProductSpace

noncomputable section

variable {d k : ℕ}

def mean (y : Fin d → ℝ) : ℝ := (∑ i, y i) / d

def residual (y : Fin d → ℝ) : Fin d → ℝ := fun i => y i - mean y

def V (y : Fin d → ℝ) := ∑ i, (y i - mean y)^2

def estimate (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  mean y + (1 - ((d : ℝ)-3) / V y) * (y i - mean y)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Rotation (n : ℕ) := E n ≃ₗᵢ[ℝ] E n

private def rotate (L : Rotation d) (y : Fin d → ℝ) := ofLp (L (toLp 2 y))

private lemma rotate_sub (L : Rotation d) (x y : Fin d → ℝ) :
    rotate L (x - y) = rotate L x - rotate L y := by
  simp [rotate]

private lemma rotate_smul (L : Rotation d) (a : ℝ) (x : Fin d → ℝ) :
    rotate L (a • x) = a • rotate L x := by
  simp [rotate]

private abbrev std (n : ℕ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

private lemma rotation_std (L : Rotation d) : MeasurePreserving (rotate L) (std d) (std d) := by
  have h₁ : MeasurePreserving (toLp 2 : (Fin d → ℝ) → E d) (std d)
      (stdGaussian (E d)) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have h₂ : MeasurePreserving L (stdGaussian (E d)) (stdGaussian (E d)) :=
    ⟨by fun_prop, stdGaussian_map L⟩
  have h₃ : MeasurePreserving (ofLp : E d → Fin d → ℝ) (stdGaussian (E d)) (std d) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  exact h₃.comp (h₂.comp h₁)

private lemma translate (μ : Fin d → ℝ) : MeasurePreserving (· + μ) (std d) (law μ 1) := by
  refine ⟨by fun_prop, ?_⟩
  have h := Measure.pi_map_pi (μ := fun _ : Fin d => gaussianReal 0 1)
    (f := fun i x => x + μ i) (fun _ => by fun_prop)
  simpa only [gaussianReal_map_add_const, zero_add, law, normal, one_pow, Real.toNNReal_one]
    using h

private lemma rotatedLaw (L : Rotation d) (μ : Fin d → ℝ) :
    MeasurePreserving (rotate L) (law μ 1) (law (rotate L μ) 1) := by
  refine ⟨(rotation_std L).measurable, ?_⟩
  rw [← (translate μ).map_eq, Measure.map_map (rotation_std L).measurable (translate μ).measurable]
  have h : rotate L ∘ (· + μ) = (· + rotate L μ) ∘ rotate L := by
    funext x
    simp [rotate]
  rw [h]
  exact ((translate (rotate L μ)).comp (rotation_std L)).map_eq

/-- Drop the first coordinate in the rotated axes. -/
private def B (L : Rotation (k+1)) (y : Fin (k+1) → ℝ) (i : Fin k) :=
  rotate L y ((0 : Fin (k+1)).succAbove i)

private lemma tailLaw (L : Rotation (k+1)) (μ : Fin (k+1) → ℝ) :
    MeasurePreserving (B L) (law μ 1) (law (B L μ) 1) := by
  have h := measurePreserving_piFinSuccAbove (fun i => normal (rotate L μ i) 1) 0
  exact (measurePreserving_snd.comp h).comp (rotatedLaw L μ)

private lemma split (L : Rotation (k+1)) (x y : Fin (k+1) → ℝ) :
    nsq (x - y) = (rotate L x 0 - rotate L y 0)^2 + nsq (B L x - B L y) := by
  have h : nsq (x - y) = nsq (rotate L (x - y)) := by
    change (∑ i, ((toLp 2 (x-y) : E (k+1)) i)^2) =
      ∑ i, (L (toLp 2 (x-y)) i)^2
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, L.norm_map]
  rw [h, rotate_sub, nsq, Fin.sum_univ_succAbove _ 0]
  rfl
