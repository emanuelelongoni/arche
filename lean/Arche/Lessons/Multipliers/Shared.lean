import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Partial derivatives and test functions on `ℝⁿ`

Shared by the certificates of this folder.
-/

open MeasureTheory Set
open scoped ContDiff

namespace Arche.Lessons.Multipliers
noncomputable section

/-- The space `ℝⁿ`. -/
abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The unit vectors of the axes. -/
abbrev e (i : Fin n) : Sp n := EuclideanSpace.single i 1

/-- The partial derivative `∂_i f`. -/
def D (i : Fin n) (f : Sp n → F) (x : Sp n) : F := fderiv ℝ f x (e i)

/-- The Laplacian `∑ ∂_i ∂_i f`. -/
def lap (f : Sp n → F) (x : Sp n) : F := ∑ i, D i (D i f) x

/-- `φ` is a test function on `U`: smooth, and `0` outside of a compact subset of `U`. -/
structure Test (U : Set (Sp n)) (φ : Sp n → F) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  sub : tsupport φ ⊆ U

lemma D_smooth {f : Sp n → F} (h : ContDiff ℝ ∞ f) (i : Fin n) : ContDiff ℝ ∞ (D i f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma D_support (i : Fin n) (f : Sp n → F) : tsupport (D i f) ⊆ tsupport f :=
  (tsupport_fderiv_apply_subset ℝ (e i))

lemma Test.D {U : Set (Sp n)} {φ : Sp n → F} (h : Test U φ) (i : Fin n) : Test U (D i φ) :=
  ⟨D_smooth h.smooth i, h.compact.fderiv_apply ℝ (e i), (D_support i φ).trans h.sub⟩

lemma Test.mono {U V : Set (Sp n)} {φ : Sp n → F} (h : Test U φ) (s : U ⊆ V) : Test V φ :=
  ⟨h.smooth, h.compact, h.sub.trans s⟩

end
end Arche.Lessons.Multipliers
