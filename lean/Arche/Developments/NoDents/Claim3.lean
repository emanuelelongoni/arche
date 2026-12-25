import Arche.Lessons.First.W5Near.NormMetric

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.near.unit-ball.no-dents`, stated in the section
"A share of each arm". The points `X` are moved by the vectors of `V`, and Mathlib writes `v +ᵥ P`
for the point `P + v`.
-/

open Arche.Lessons.First.W5Near.NormMetric

/-- The claim `m3`. As in the text one goes the share `1 - s` of the first arm, and from there the
share `s` of the second, which is as good there as it was from `P`. -/
theorem certificate {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (d : X → X → ℝ)
    (hd : IsDistance d)
    (same : ∀ (P Q : X) (v : V), d (v +ᵥ P) (v +ᵥ Q) = d P Q)
    (proportion : ∀ (P : X) (v : V) (t : ℝ), d P (t • v +ᵥ P) = |t| * d P (v +ᵥ P))
    (P : X) (v w : V) (hv : d P (v +ᵥ P) ≤ 1) (hw : d P (w +ᵥ P) ≤ 1)
    (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    d P (((1 - s) • v + s • w) +ᵥ P) ≤ 1 := by
  have h1' : 0 ≤ 1 - s := by linarith
  -- the place after the share of the first arm
  let M : X := (1 - s) • v +ᵥ P
  have first : d P M = (1 - s) * d P (v +ᵥ P) := by
    rw [proportion, abs_of_nonneg h1']
  have second : d M (s • w +ᵥ M) = s * d P (w +ᵥ P) := by
    rw [moved_equally same P M, proportion, abs_of_nonneg h0]
  calc d P (((1 - s) • v + s • w) +ᵥ P) = d P (s • w +ᵥ M) := by
        rw [vadd_vadd, add_comm]
    _ ≤ d P M + d M (s • w +ᵥ M) := hd.triangle _ _ _
    _ ≤ (1 - s) * 1 + s * 1 := by
        rw [first, second]
        exact add_le_add (mul_le_mul_of_nonneg_left hv h1') (mul_le_mul_of_nonneg_left hw h0)
    _ = 1 := by ring

end Arche.Developments.NoDents.Claim3
