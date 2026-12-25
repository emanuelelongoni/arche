import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.OneMoreThanItself.Claim2

open Polynomial

/-!
Certificate for the claim `m2` of `dev.lin.annihilate.equation.one-more-than-itself`, stated in the
section "The shortest equation". The variable `t` is Mathlib's `X`.
-/

/-- On a real vector space other than `0` the identity `T = 1` satisfies `(T - 1)(T - 2) = 0`, that
is, the polynomial `(t - 1)(t - 2)` gives `0` at it, and `2` is not an eigenvalue of it. If `g` is
an element of a group with `g ^ 12 = 1` and `g ^ 18 = 1`, then `g ^ 6 = 1`. -/
theorem certificate :
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [Nontrivial V],
      ((1 : Module.End ℝ V) - 1) * (1 - (2 : ℝ) • 1) = 0 ∧
      aeval (1 : Module.End ℝ V) ((X - C 1) * (X - C 2) : ℝ[X]) = 0 ∧
      ¬ Module.End.HasEigenvalue (1 : Module.End ℝ V) 2) ∧
    ∀ (G : Type*) [Group G] (g : G), g ^ 12 = 1 → g ^ 18 = 1 → g ^ 6 = 1 := by
  refine ⟨fun V _ _ _ => ⟨by simp, by simp, fun h => ?_⟩, fun G _ g h12 h18 => ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have h1 : v = (2 : ℝ) • v := hv.apply_eq_smul
    rw [two_smul] at h1
    exact hv.2 (left_eq_add.1 h1)
  · rw [show 18 = 12 + 6 from rfl, pow_add, h12, one_mul] at h18
    exact h18

end Arche.Developments.OneMoreThanItself.Claim2
