import Mathlib
open scoped RealInnerProductSpace
open Matrix WithLp
noncomputable section
namespace Arche.Lessons.Astra.GeoEight1.Shared
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Z (n : ℕ) := Fin n → ℤ
variable {n : ℕ}

def pt (A : Mat n) (m : Z n) : E n :=
  toLp 2 (A *ᵥ fun i => (m i : ℝ))

def phase (y x : E n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (⟪y,x⟫ : ℂ))

def hat (f : E n → ℝ) (y : E n) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪y,x⟫ : ℂ)) * (f x : ℂ)

def Major (A : Mat n) (f : E n → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ b : Z n → ℝ, Summable b ∧
    ∀ v : E n, ‖v‖ ≤ R → ∀ m : Z n, ‖f (pt A m + v)‖ ≤ b m

def Decay (f : E n → ℝ) (C : ℝ) : Prop :=
  ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖)^(n+1)

end Arche.Lessons.Astra.GeoEight1.Shared
