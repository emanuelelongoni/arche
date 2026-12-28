import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Critical

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Hessian

open Real Critical
noncomputable section

abbrev P := ℝ × ℝ
def H (p : P) := fderiv ℝ (fderiv ℝ height) p

lemma formula (p u v : P) :
    H p u v = -(2*π)^2 * cos (2*π*p.1) * u.1 * v.1 -
               (2*π)^2 * cos (2*π*p.2) * u.2 * v.2 := by
  let x : P →L[ℝ] ℝ := (2*π) • ContinuousLinearMap.fst ℝ ℝ ℝ
  let y : P →L[ℝ] ℝ := (2*π) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have d : fderiv ℝ height = fun z => -sin (x z) • x + -sin (y z) • y := by
    funext z
    exact Critical.differential z
  have h := ((x.hasFDerivAt (x := p)).sin.neg.smul_const x).add
    ((y.hasFDerivAt (x := p)).sin.neg.smul_const y)
  unfold H
  rw [d]
  erw [h.fderiv]
  simp [x,y]
  ring

def Regular (p : P) : Prop := ∀ u : P, (∀ v : P, H p u v = 0) → u = 0
def Peak (p : P) : Prop := Regular p ∧ ∀ v : P, v ≠ 0 → H p v v < 0
def Pit (p : P) : Prop := Regular p ∧ ∀ v : P, v ≠ 0 → 0 < H p v v
def Pass (p : P) : Prop := Regular p ∧ (∃ v, H p v v < 0) ∧ ∃ v, 0 < H p v v

lemma half : 2 * π * 2⁻¹ = π := by ring

lemma regular {p : P} (x : p.1 = 0 ∨ p.1 = 1/2) (y : p.2 = 0 ∨ p.2 = 1/2) :
    Regular p := by
  intro u h
  have hx := h (1,0)
  have hy := h (0,1)
  apply Prod.ext
  · rcases x with e|e <;> simpa [formula,e,half,Real.pi_ne_zero] using hx
  · rcases y with e|e <;> simpa [formula,e,half,Real.pi_ne_zero] using hy

lemma pos {v : P} (h : v ≠ 0) : 0 < (2*π)^2 * (v.1^2 + v.2^2) := by
  apply mul_pos (by positivity)
  by_cases x : v.1 = 0
  · have y : v.2 ≠ 0 := fun y => h (Prod.ext x y)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero y)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero x) (sq_nonneg _)

/-- Hessian signatures at representatives in the fundamental square. -/
theorem certificate :
    Peak (0,0) ∧ Pit (1/2,1/2) ∧ Pass (0,1/2) ∧ Pass (1/2,0) := by
  refine ⟨⟨regular (.inl rfl) (.inl rfl),?_⟩, ⟨regular (.inr rfl) (.inr rfl),?_⟩,
    ⟨regular (.inl rfl) (.inr rfl), ⟨(1,0),?_⟩, ⟨(0,1),?_⟩⟩,
    ⟨regular (.inr rfl) (.inl rfl), ⟨(0,1),?_⟩, ⟨(1,0),?_⟩⟩⟩
  · intro v hv
    simp [formula]
    nlinarith [pos hv]
  · intro v hv
    simp [formula,half]
    nlinarith [pos hv]
  all_goals simp [formula,half]; nlinarith [Real.pi_pos]

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Hessian
