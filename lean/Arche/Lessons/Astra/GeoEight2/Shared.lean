import Mathlib
namespace Arche.Lessons.Astra.GeoEight2.Shared
open Complex Set
open scoped Real
noncomputable section

def H : Set ℂ := {z | 0 < z.im}
def disk := Metric.ball (0 : ℂ) 1
def p (z : ℂ) := cexp (π * I * z)
def q (z : ℂ) := p z ^ 2
def T (e : ℂ) (r : ℂ → ℂ) (z : ℂ) := e * z^2 * r (-1/z)

def Conditions (e : ℂ) (r : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ r H ∧
  (∀ z ∈ H, r (z+1) = e * r z) ∧
  (∀ z ∈ H, T e r (z+1) - 2*T e r z + T e r (z-1) = 2*r z) ∧
  (∃ C : ℝ, ∀ z : ℂ, 1/2 ≤ z.im → ‖r z‖ ≤ C * Real.exp (-π * z.im)) ∧
  (∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im →
    ‖T e r z‖ ≤ C * (1 + ‖z‖^2) * Real.exp (2*π*z.im))

def phi (E₂ E₄ E₆ D : ℂ → ℂ) (z : ℂ) := (E₂ z * E₄ z - E₆ z)^2 / D z
def psi (U V W : ℂ → ℂ) (z : ℂ) := 128*((U z + V z)/W z^2 + (U z - W z)/V z^2)

def PlusError (r : ℂ → ℂ) (t : ℝ) :=
  T 1 r (t * I) + 36/(π:ℂ)^2 * Real.exp (2*π*t) - 8640/(π:ℂ)*t + 18144/(π:ℂ)^2
def MinusError (r : ℂ → ℂ) (t : ℝ) :=
  T (-1) r (t * I) - Real.exp (2*π*t) - 144

lemma pnorm (z : ℂ) : ‖p z‖ = Real.exp (-π*z.im) := by
  simp [p, Complex.norm_exp]
lemma qnorm (z : ℂ) : ‖q z‖ = Real.exp (-(2*π)*z.im) := by
  rw [q, norm_pow, pnorm, sq, ← Real.exp_add]
  congr 1
  ring

lemma qaxis (t : ℝ) : q (t*I) = ↑(Real.exp (-(2*π)*t)) := by
  rw [q, p, sq, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  simp

end
end Arche.Lessons.Astra.GeoEight2.Shared

