import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace Arche.Developments.MoveTheList.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.annihilate.cyclic.move-the-list`, the example in the
section "What one vector reaches".
-/

/-- The claim `m2`: if `T v = v` and `T w = 2 w` with `v` and `w` not 0 in a real space of
dimension 2, then `v + w` and `T (v + w)` form a basis. -/
theorem certificate {V : Type*} [AddCommGroup V] [Module ℝ V] (hV : Module.finrank ℝ V = 2)
    (T : V →ₗ[ℝ] V) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (hTv : T v = v)
    (hTw : T w = (2 : ℝ) • w) :
    ∃ b : Module.Basis (Fin 2) ℝ V, b 0 = v + w ∧ b 1 = T (v + w) := by
  have hT : T (v + w) = v + (2 : ℝ) • w := by rw [map_add, hTv, hTw]
  have hli : LinearIndependent ℝ ![v + w, T (v + w)] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    rw [hT] at h
    have h1 : (s + t) • v + (s + 2 * t) • w = 0 := by
      rw [← h]
      module
    have h2 : (s + t) • v + (2 * (s + 2 * t)) • w = 0 := by
      have := congrArg T h1
      rw [map_add, map_smul, map_smul, hTv, hTw, map_zero] at this
      rw [← this]
      module
    have h3 : (s + 2 * t) • w = 0 := by
      have : (s + 2 * t) • w = ((s + t) • v + (2 * (s + 2 * t)) • w) -
        ((s + t) • v + (s + 2 * t) • w) := by module
      rw [this, h1, h2, sub_zero]
    have h4 : (s + t) • v = 0 := by rwa [h3, add_zero] at h1
    have h5 := (smul_eq_zero.1 h3).resolve_right hw
    have h6 := (smul_eq_zero.1 h4).resolve_right hv
    exact ⟨by linear_combination 2 * h6 - h5, by linear_combination h5 - h6⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV]), ?_, ?_⟩ <;> simp

end Arche.Developments.MoveTheList.Claim2
