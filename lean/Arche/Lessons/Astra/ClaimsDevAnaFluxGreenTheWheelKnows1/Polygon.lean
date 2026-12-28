import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Polygon
noncomputable section

open MeasureTheory
abbrev Point := ℝ × ℝ

def side (P Q : Point → ℝ) (p q : Point) : ℝ :=
  ∫ t in (0:ℝ)..1, P (p + t • (q-p)) * (q.1-p.1) +
    Q (p + t • (q-p)) * (q.2-p.2)

def curl (P Q : Point → ℝ) (z : Point) : ℝ :=
  fderiv ℝ Q z (1,0) - fderiv ℝ P z (0,1)

def first (p : Point) := -(p.2 * (2:ℝ)⁻¹)
def second (p : Point) := p.1 * (2:ℝ)⁻¹

lemma one (z : Point) : curl first second z = 1 := by
  have h₁ : HasFDerivAt first _ z :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)).mul_const (2:ℝ)⁻¹).neg
  have h₂ : HasFDerivAt second _ z :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)).mul_const (2:ℝ)⁻¹
  rw [curl, h₁.fderiv, h₂.fderiv]
  norm_num

lemma side_area (p q : Point) :
    side first second p q = (p.1 * q.2 - q.1 * p.2) / 2 := by
  have h (t : ℝ) : first (p + t • (q-p)) * (q.1-p.1) +
      second (p + t • (q-p)) * (q.2-p.2) =
      (p.1 * q.2 - q.1 * p.2) / 2 := by
    simp [first, second]
    ring
  simp [side, h]

/-- Apply ana.flux.green on the polygon to the area form. -/
theorem shoelace {n : ℕ} [NeZero n] (v : Fin n → Point) (D : Set Point)
    (green : ∀ P Q : Point → ℝ, ContDiff ℝ 1 P → ContDiff ℝ 1 Q →
      ∑ i, side P Q (v i) (v (i+1)) = ∫ z in D, curl P Q z) :
    volume.real D = (∑ i, ((v i).1 * (v (i+1)).2 - (v (i+1)).1 * (v i).2)) / 2 := by
  have h := green first second (by unfold first; fun_prop) (by unfold second; fun_prop)
  simpa [side_area, one, ← Finset.sum_div] using h.symm

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Polygon
