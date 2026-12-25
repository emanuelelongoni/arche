import Mathlib.Algebra.Torsor.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhenFlatsMeet.Claim8

/-!
Certificate for the claim `m8` of `dev.geo.affine.meet.when-flats-meet`, the problem "The sailor's
rule". The ships start at the points `P` and `P + d` and sail with the velocities `v` and `w`, so at
the time `t` they are at `P + t v` and `P + d + t w`. Mathlib writes the shift on the left.
-/

/-- The claim `m8`. -/
theorem certificate (V : Type*) [AddCommGroup V] [Module ℝ V] (d v w : V) (hd : d ≠ 0) :
    -- the shift from the first ship to the second at the time `t` is `d - t (v - w)`
    (∀ (X : Type*) [AddTorsor V X] (P : X) (t : ℝ),
      ((t • w) +ᵥ (d +ᵥ P)) -ᵥ ((t • v) +ᵥ P) = d - t • (v - w) ∧
      -- and so the ships are at the same place exactly if `d = t (v - w)`
      ((t • v) +ᵥ P = (t • w) +ᵥ (d +ᵥ P) ↔ d = t • (v - w))) ∧
    -- there is such a `t` if and only if `d` is a multiple of `v - w`
    ((∃ t : ℝ, d = t • (v - w)) ↔ d ∈ Submodule.span ℝ {v - w}) ∧
    -- at the time `t₁` the second ship is seen in the same direction, and nearer
    ∀ t₁ c : ℝ, 0 < t₁ → 0 < c → c < 1 → d - t₁ • (v - w) = c • d →
      -- the ships collide at the time `t₁ / (1 - c)`, later than `t₁`, and at no other time
      t₁ < t₁ / (1 - c) ∧ d - (t₁ / (1 - c)) • (v - w) = 0 ∧
      ∀ t : ℝ, d - t • (v - w) = 0 → t = t₁ / (1 - c) := by
  refine ⟨fun X _ P t => ?_, ?_, fun t₁ c ht h0 h1 h => ?_⟩
  · have e : ((t • w) +ᵥ (d +ᵥ P)) -ᵥ ((t • v) +ᵥ P) = d - t • (v - w) := by
      rw [vadd_vadd, vadd_vsub_vadd_cancel_right]
      module
    refine ⟨e, ?_⟩
    rw [eq_comm, ← vsub_eq_zero_iff_eq (G := V), e, sub_eq_zero]
  · rw [Submodule.mem_span_singleton]
    exact exists_congr fun t => eq_comm
  · have hc : 0 < 1 - c := sub_pos.2 h1
    have h2 : t₁ • (v - w) = (1 - c) • d := by
      rw [sub_smul, one_smul, ← h, sub_sub_cancel]
    have h3 : d = (t₁ / (1 - c)) • (v - w) := by
      rw [div_eq_inv_mul, mul_smul, h2, inv_smul_smul₀ hc.ne']
    refine ⟨?_, sub_eq_zero.2 h3, fun t ht' => ?_⟩
    · rw [lt_div_iff₀ hc]
      nlinarith
    · have hvw : v - w ≠ 0 := fun h4 => hd (by rw [h3, h4, smul_zero])
      exact smul_left_injective ℝ hvw ((sub_eq_zero.1 ht').symm.trans h3)

end Arche.Developments.WhenFlatsMeet.Claim8
