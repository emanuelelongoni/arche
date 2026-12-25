import Arche.Lessons.First.W5Linearise.Determinant

set_option autoImplicit false

namespace Arche.Developments.PercentsAdd.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.linearise.determinant.percents-add`, stated in the exercise
"The derivative at the map that does nothing". `det` and `tr` are Mathlib's determinant and trace of a
linear map, taken for bounded linear maps. The volume bound and the expansion are those of the
certificate of `ana.linearise.determinant`.
-/

open Finset Module
open Arche.Lessons.First.L2Volume.Scaling
open Arche.Lessons.First.W5Linearise.Determinant

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- The terms with at least two changed edges: the sum over all sets `S` of at least two places of
the values of `f` with `H bᵢ` at the places of `S` and `bᵢ` elsewhere. -/
noncomputable def r (f : V [⋀^Fin n]→ₗ[ℝ] ℝ) (b : Basis (Fin n) ℝ V) (H : V →L[ℝ] V) : ℝ :=
  ∑ S : Finset (Fin n) with 2 ≤ S.card, f fun i => if i ∈ S then H (b i) else b i

/-- The claim `m2`. It holds for `n = 0` too. -/
theorem certificate (b : Basis (Fin n) ℝ V) (f : V [⋀^Fin n]→ₗ[ℝ] ℝ) (hf : f b = 1) :
    (∀ H : V →L[ℝ] V, det (1 + H) = 1 + tr H + r f b H) ∧
    (∃ C' : ℝ, ∀ H : V →L[ℝ] V, ‖H‖ ≤ 1 → |r f b H| ≤ C' * ‖H‖ ^ 2) ∧
    ∃ L : (V →L[ℝ] V) →L[ℝ] ℝ, HasFDerivAt det L (1 : V →L[ℝ] V) ∧ ∀ H, L H = tr H := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have e : f = omega b := by rw [multiple b f, hf, one_smul]
  have rest (H : V →L[ℝ] V) : det (1 + H) - 1 - tr H = r f b H := by
    rw [remainder b H, e]
    rfl
  refine ⟨fun H => by rw [← rest H]; ring, ?_, trL ℝ V, at_identity, trL_apply⟩
  obtain ⟨C, h⟩ := second_order b
  exact ⟨C, fun H hH => by rw [← rest H]; exact h H hH⟩

end Arche.Developments.PercentsAdd.Claim2
