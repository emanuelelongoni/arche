import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Loops
noncomputable section

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finitely many C¹ pieces in the domain of the field. -/
inductive Pieces (U : Set E) : {a b : E} → Path a b → Prop
  | smooth {a b} {γ : Path a b} (h : ContDiffOn ℝ 1 γ.extend (Set.Icc 0 1))
      (inside : ∀ t, γ t ∈ U) : Pieces U γ
  | join {a b c} {γ : Path a b} {δ : Path b c}
      (h : Pieces U γ) (k : Pieces U δ) : Pieces U (γ.trans δ)

lemma integrable {a b : E} {U : Set E} {γ : Path a b}
    {ω : E → E →L[ℝ] ℝ} (hω : ContinuousOn ω U) (h : Pieces U γ) :
    CurveIntegrable ω γ := by
  induction h with
  | smooth h i => exact hω.curveIntegrable_of_contDiffOn h i
  | join _ _ ih ik => exact ih.trans ik

abbrev Point := ℝ × ℝ

def field (P Q : Point → ℝ) (z : Point) : Point →L[ℝ] ℝ :=
  P z • ContinuousLinearMap.fst ℝ ℝ ℝ + Q z • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The input from ana.flux.green on an individual positively oriented loop. -/
def Green {x : Point} (γ : Path x x) (D : Set Point) : Prop :=
  ∀ P Q : Point → ℝ, ContDiff ℝ 1 P → ContDiff ℝ 1 Q →
    curveIntegral (field P Q) γ =
      ∫ z in D, fderiv ℝ Q z (1,0) - fderiv ℝ P z (0,1)

def vertical := field (fun _ => 0) Prod.fst

lemma area {x : Point} {γ : Path x x} {D : Set Point} (h : Green γ D) :
    curveIntegral vertical γ = volume.real D := by
  have d (z : Point) : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have e := h (fun _ => 0) Prod.fst (by fun_prop) (by fun_prop)
  simpa [vertical, (d _).fderiv] using e

theorem certificate :
    (∀ {x : E} {U : Set E} (ω : E → E →L[ℝ] ℝ) (γ δ : Path x x),
      ContinuousOn ω U → Pieces U γ → Pieces U δ →
      curveIntegral ω (γ.trans δ) = curveIntegral ω γ + curveIntegral ω δ) ∧
    (∀ {x : Point} (γ δ : Path x x) (A B : Set Point),
      Pieces Set.univ γ → Pieces Set.univ δ →
      Green γ A → Green δ B → volume.real A = 5 → volume.real B = 3 →
      curveIntegral vertical (γ.trans δ.symm) = 2) := by
  constructor
  · intro x U ω γ δ hw hg hd
    exact curveIntegral_trans (integrable hw hg) (integrable hw hd)
  · intro x γ δ A B hγ hδ g k ha hb
    have hc : ContinuousOn vertical Set.univ := by
      unfold vertical field
      fun_prop
    rw [curveIntegral_trans (integrable hc hγ) (integrable hc hδ).symm,
      curveIntegral_symm, area g, area k, ha, hb]
    norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Loops
