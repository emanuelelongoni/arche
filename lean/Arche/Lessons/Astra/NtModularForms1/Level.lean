import Arche.Lessons.Astra.NtModularForms1.Identify
import Arche.Lessons.Astra.NtModularForms1.Signs
open UpperHalfPlane hiding I
open ModularForm ModularGroup Complex EisensteinSeries Filter Topology
open scoped Real MatrixGroups Modular
open Arche.Lessons.ModularForms
open HalfPlane (HP)
namespace Arche.Lessons.Astra.NtModularForms1.Level
open Shared
noncomputable section
local notation "Δ" => ModularForm.discriminant

open Series Identify
open FourSquaresTheta (r4)
open FourSquaresEisenstein (sigma)

theorem certificate :
    r4 0 = 1 ∧
    (∀ z : ℂ, 0 < z.im →
      HasSum (fun n : ℕ => (if Odd n then 16 * (sigma n : ℂ) else 0) * cexp (π*I*z)^n) (U z) ∧
      HasSum (fun n : ℕ => (r4 n : ℂ) * cexp (π*I*z)^n) (V z) ∧
      HasSum (fun n : ℕ => (-1 : ℂ)^n * (r4 n : ℂ) * cexp (π*I*z)^n) (W z) ∧
      V z = U z + W z ∧
      (U (z+1) = -U z ∧ V (z+1) = W z ∧ W (z+1) = V z) ∧
      U (-1/z) = -z^2*W z ∧ V (-1/z) = -z^2*V z ∧ W (-1/z) = -z^2*U z) ∧
    (∀ z : ℍ, E₄ z = U z ^ 2 + U z * W z + W z ^ 2 ∧
      E₆ z = (U z + V z)*(V z + W z)*(W z - U z)/2 ∧
      Δ z = (U z * V z * W z)^2/256) ∧
    (∀ z : ℍ, U z ≠ 0 ∧ V z ≠ 0 ∧ W z ≠ 0) ∧
    ∀ t : ℝ, 0 < t → ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      U (t*I) = a ∧ V (t*I) = b ∧ W (t*I) = c := by
  refine ⟨r4_zero,fun z hz => ⟨seriesU hz,seriesV hz,seriesW hz,V_eq z,shift hz,invs hz⟩,
    identities,?_,Signs.positive⟩
  intro z
  have h := discriminant_ne_zero z
  rw [twelve] at h
  exact ⟨fun e => h (by simp [e]),fun e => h (by simp [e]),fun e => h (by simp [e])⟩

