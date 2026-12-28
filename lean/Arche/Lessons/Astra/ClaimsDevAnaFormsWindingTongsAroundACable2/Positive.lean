import Mathlib

noncomputable section
open Set
open scoped ContDiff

namespace Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Positive

def AllExact (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) :=
  ∀ W : E → E →L[ℝ] ℝ, (∀ x ∈ s, ContDiffAt ℝ ∞ W x) →
    (∀ x ∈ s, ∀ u v, fderiv ℝ W x u v = fderiv ℝ W x v u) →
      ∃ f : E → ℝ, (∀ x ∈ s, ContDiffAt ℝ ∞ f x) ∧ ∀ x ∈ s, fderiv ℝ f x = W x

