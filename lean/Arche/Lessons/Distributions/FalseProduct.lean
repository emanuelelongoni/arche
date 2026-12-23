import Arche.Lessons.Distributions.Sokhotski
import Arche.Lessons.Distributions.Higher
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
open Arche.Lessons.Distributions.PrincipalValue
namespace Arche.Lessons.Distributions.FalseProduct

/-- A smooth function gives a distribution. -/
lemma locInt_smooth {a : ℝ → ℂ} (ha : ContDiffOn ℝ ∞ a (⊤ : Opens ℝ)) :
    LocInt (⊤ : Opens ℝ) a := locInt_of_continuousOn ha.continuousOn

/-- The refuted claim: a bilinear associative product on all distributions on `ℝ` that agrees, on both
sides, with the product `aT` for each smooth function `a`. -/
def Claim : Prop := ∃ m : DistrR →ₗ[ℂ] DistrR →ₗ[ℂ] DistrR,
  (∀ R S T, m (m R S) T = m R (m S T)) ∧
  ∀ (a : ℝ → ℂ) (ha : ContDiffOn ℝ ∞ a (⊤ : Opens ℝ)) (T : DistrR),
    m (ofFun a (locInt_smooth ha)) T = mD a ha T ∧ m T (ofFun a (locInt_smooth ha)) = mD a ha T

/-- `1 · T = T`. -/
lemma one_mul_distr (T : DistrR) : mD (fun _ : ℝ => (1 : ℂ)) contDiffOn_const T = T := by
  ext φ
  rw [mD_apply]
  congr 1; ext x; simp

/-- `(x δ)(φ) = 0 · φ(0) = 0`. -/
lemma x_mul_delta : mD (fun x : ℝ => (x : ℂ)) id_smooth (delta 0) = 0 := by
  ext φ; simp

/-- `δ(φ) = φ(0)` is not always `0`. -/
lemma delta_ne_zero : (delta 0 : DistrR) ≠ 0 := by
  intro h
  obtain ⟨χ, h1, -⟩ := Higher.exists_cutoff (E := ℝ)
  have h2 : (delta 0 : DistrR) χ = 0 := by rw [h]; rfl
  rw [delta_apply, h1 0 (by simp)] at h2
  exact one_ne_zero h2

/-- `ana.distributions.false-product.witness`. With `pv 1/x`, `x` and `δ` an associative product
would give `δ = (pv 1/x · x) · δ = pv 1/x · (x · δ) = 0`. -/
theorem falseProduct : ¬Claim := by
  rintro ⟨m, assoc, smooth⟩
  apply delta_ne_zero
  have h1 : m pv (ofFun _ (locInt_smooth id_smooth)) =
      ofFun (fun _ => 1) (locInt_smooth contDiffOn_const) :=
    (smooth _ id_smooth pv).2.trans x_mul_pv
  calc (delta 0 : DistrR)
      = m (ofFun (fun _ => 1) (locInt_smooth contDiffOn_const)) (delta 0) := by
        rw [(smooth _ contDiffOn_const _).1, one_mul_distr]
    _ = m (m pv (ofFun _ (locInt_smooth id_smooth))) (delta 0) := by rw [h1]
    _ = m pv (m (ofFun _ (locInt_smooth id_smooth)) (delta 0)) := assoc _ _ _
    _ = m pv 0 := by rw [(smooth _ id_smooth _).1, x_mul_delta]
    _ = 0 := map_zero _

end Arche.Lessons.Distributions.FalseProduct
