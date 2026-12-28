import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Payments
noncomputable section

open Set

def line (S : ℝ → ℝ → ℝ) (q p : ℝ) := p * S q 1 + (1-p) * S q 0

def honest (S : ℝ → ℝ → ℝ) : Prop :=
  ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, p ≠ q → line S q p < line S p p

theorem tangents :
    (∀ G D : ℝ → ℝ, StrictConvexOn ℝ (Icc 0 1) G →
      (∀ q ∈ Icc (0:ℝ) 1, HasDerivWithinAt G (D q) (Icc 0 1) q) →
      honest (fun q x => G q + D q * (x-q))) ∧
    (∀ S, honest S → let G := fun p => line S p p
      ∀ q ∈ Icc (0:ℝ) 1, line S q q = G q ∧
        (∀ p, line S q p = (S q 1 - S q 0) * p + S q 0) ∧
        ∀ p ∈ Icc (0:ℝ) 1, p ≠ q → line S q p < G p) := by
  constructor
  · intro G D convex hd p hp q hq hne
    unfold line
    rcases lt_or_gt_of_ne hne with lt | gt
    · have h := convex.slope_lt_of_hasDerivWithinAt hp hq lt (hd q hq)
      rw [slope_def_field] at h
      linarith only [(div_lt_iff₀ (sub_pos.mpr lt)).mp h]
    · have h := convex.lt_slope_of_hasDerivWithinAt hq hp gt (hd q hq)
      rw [slope_def_field] at h
      linarith only [(lt_div_iff₀ (sub_pos.mpr gt)).mp h]
  · intro S h G q hq
    exact ⟨rfl, fun p => by unfold line; ring, fun p hp => h p hp q hq⟩

theorem umbrella (q x : ℝ) (_hq : q ∈ Icc (0:ℝ) 1) (hx : x = 0 ∨ x = 1) :
    (∫ c in (0:ℝ)..q, c) + (1-q)*x = 1/2*(x-q)^2 + 1/2*x := by
  rw [intervalIntegral.integral_id]
  rcases hx with rfl | rfl <;> ring

end
end Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Payments
