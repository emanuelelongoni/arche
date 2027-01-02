import Arche.Lessons.Forms.Divergence
namespace Arche.Lessons.Astra.AnaFlux1.Shared
open Real Set Arche.Lessons.Forms.Divergence
noncomputable section
abbrev Space := E 3
def mass (ρ : ℝ → ℝ) (r : ℝ) := ∫ t in (0:ℝ)..r, 4*π*t^2*ρ t
def coeff (ρ : ℝ → ℝ) (r : ℝ) := if r = 0 then 4*π/3 * ρ 0 else mass ρ r / r^3
def field (ρ : ℝ → ℝ) (x : Space) := coeff ρ ‖x‖ • x
def Radial (F : Space → Space) := ∃ h : ℝ → ℝ, ∀ x : Space, x ≠ 0 →
  F x = h ‖x‖ • (‖x‖⁻¹ • x)
end
end Arche.Lessons.Astra.AnaFlux1.Shared
