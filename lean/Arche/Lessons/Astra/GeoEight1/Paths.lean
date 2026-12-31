import Arche.Lessons.Astra.GeoEight1.Shared

open Complex Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Astra.GeoEight1.Paths
open Shared

def H := {z : ℂ | 0 < z.im}
def invS (z : ℂ) : ℂ := -1/z
def Phi (ε : ℂ) (ρ : ℂ → ℂ) (z : ℂ) : ℂ := ε * z^2 * ρ (invS z)
def ker (s z : ℂ) : ℂ := exp (Real.pi * I * s * z)
def seg (b t : ℝ) : ℂ := b + (I - b) * t
def ray (t : ℝ) : ℂ := I*t
def U := Ioc (0:ℝ) 1
def T := Ioi (1:ℝ)

structure Data (ε : ℂ) (ρ : ℂ → ℂ) (C : ℝ) : Prop where
  sign : ε = 1 ∨ ε = -1
  hol : DifferentiableOn ℂ ρ H
  per : ∀ z ∈ H, ρ (z+1) = ε * ρ z
  diff : ∀ z ∈ H, Phi ε ρ (z+1) - 2*Phi ε ρ z + Phi ε ρ (z-1) = 2*ρ z
  nonneg : 0 ≤ C
  bound : ∀ z : ℂ, 1/2 ≤ z.im → ‖ρ z‖ ≤ C * Real.exp (-Real.pi * z.im)

def weight (ε : ℂ) (ρ : ℂ → ℂ) (b t : ℝ) : ℂ :=
  (I-b) * Phi ε ρ (seg b t - b)
def tail (ρ : ℂ → ℂ) (t : ℝ) : ℂ := I * ρ (ray t)
def piece (ε : ℂ) (ρ : ℂ → ℂ) (b : ℝ) (s : ℂ) : ℂ :=
  ∫ t in U, weight ε ρ b t * ker s (seg b t)
def last (ρ : ℂ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in T, tail ρ t * ker s (ray t)
def h (ε : ℂ) (ρ : ℂ → ℂ) (s : ℂ) : ℂ :=
  I * (piece ε ρ (-1) s + piece ε ρ 1 s - 2 * piece ε ρ 0 s + 2 * last ρ s)
def sq (x : E 8) : ℂ := (‖x‖:ℂ)^2
def function (ε : ℂ) (ρ : ℂ → ℂ) (x : E 8) : ℂ := h ε ρ (sq x)
def transform (f : E 8 → ℂ) (y : E 8) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪y,x⟫ : ℂ)) * f x

end Arche.Lessons.Astra.GeoEight1.Paths
