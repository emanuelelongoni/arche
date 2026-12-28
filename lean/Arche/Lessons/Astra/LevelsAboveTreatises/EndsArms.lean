import Mathlib
import Arche.Lessons.Quivers.Dynkin

namespace Arche.Lessons.Astra.LevelsAboveTreatises.EndsArms
open Finset Arche.Lessons.Quivers Arche.Lessons.Quivers.Dynkin
open Arche.Lessons.Quivers.Graphs

/-- An arm of m+1 knots, numbered inward from 1. -/
theorem arm (x : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range m, (x (j+1)^2 - x (j+1) * x (j+2)) =
      ∑ j ∈ range m, ((j+2:ℝ)/(2*(j+1))) *
        (x (j+1) - (j+1:ℝ)/(j+2)*x (j+2))^2 -
      (m:ℝ)/(2*(m+1))*x (m+1)^2 := squares x m

/-- n counts the knots excluding the middle on each arm. The
nonpositive witness scales the linear falloff i/p by pqr. -/
theorem hinge (n : Fin 3 → ℕ) :
    (∀ y : Option (Arm n) → ℝ, form (starG n) y =
      ∑ k, ∑ j ∈ range (n k), ((j+2:ℝ)/(2*(j+1))) * sq n y k j ^ 2 +
      1/2 * (∑ k, 1 / ((n k : ℝ) + 1) - 1) * y none ^ 2) ∧
    ((∀ y : Option (Arm n) → ℝ, y ≠ 0 → 0 < form (starG n) y) ↔
      1 < ∑ k, 1 / ((n k : ℝ) + 1)) := by
  refine ⟨form_squares n,?_,pos_of_lt n⟩
  intro hp
  by_contra! h
  obtain ⟨y,hy,hq⟩ := nonpos_of_le n h
  have hn : (fun i => (y i : ℝ)) ≠ 0 := by
    intro he
    exact hy (funext fun i => by simpa using congrFun he i)
  have he : ((form (starG n) y : ℤ) : ℝ) = form (starG n) fun i => (y i : ℝ) := by
    unfold form; push_cast; rfl
  have hpos := hp _ hn
  rw [←he] at hpos
  exact hq.not_gt (by exact_mod_cast hpos)

theorem classification {I A : Type} [Fintype I] [Fintype A] (G : Quiv I A)
    (connected : G.Connected) :
    (∀ x : I → ℝ, x ≠ 0 → 0 < form G x) ↔ OnList G := dynkin connected

end Arche.Lessons.Astra.LevelsAboveTreatises.EndsArms
