import Arche.Lessons.Astra.GeoCurvesCurves2.Measure
import Arche.Lessons.Astra.GeoCurvesCurves2.Winding

namespace Arche.Lessons.Astra.GeoCurvesCurves2.Eight
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves2.Shared
open Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.SecondProofs.Curves hiding side
open Arche.Lessons.Astra.GeoCurvesCurves2.Lobes Arche.Lessons.Astra.GeoCurvesCurves2.Regions Arche.Lessons.Astra.GeoCurvesCurves2.Measure Arche.Lessons.Astra.GeoCurvesCurves2.Winding
variable {z w : ℂ} {t : ℝ}

lemma null : volume J = 0 := by
  let S := {p : ℝ × ℝ | p.2^2 = p.1^2 * (1-p.1^2)}
  have ms : MeasurableSet S := (isClosed_eq (by fun_prop : Continuous (fun p : ℝ × ℝ => p.2^2))
    (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1^2 * (1-p.1^2)))).measurableSet
  have eq : J = measurableEquivRealProd ⁻¹' S := by
    rw [curve]; ext z; simp [S,F,sub_eq_zero]
  have fiber (x : ℝ) : volume (Prod.mk x ⁻¹' S) = 0 := by
    let a := √(x^2 * (1-x^2))
    refine measure_mono_null (t := {a,-a}) ?_ (((finite_singleton _).insert _).measure_zero volume)
    intro t ht
    have e : t^2 = x^2 * (1-x^2) := ht
    have q : t^2 = a^2 := by rw [show a = |t| by unfold a; rw [← e,Real.sqrt_sq_eq_abs],sq_abs]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp q
  rw [eq,volume_preserving_equiv_real_prod.measure_preimage ms.nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_apply ms]
  simp [fiber]

lemma signs : Integrable W ∧ (∫ z, W z) = (signed : ℂ) := by
  have ae : W =ᵐ[volume] fun z => L.indicator (fun _ => (1:ℂ)) z - R.indicator (fun _ => (1:ℂ)) z := by
    have h : ∀ᵐ z ∂volume, z ∉ J := by rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using null
    filter_upwards [h] with z hz
    by_cases hr : z ∈ R
    · have hl := disjoint_left.mp separate hr
      rw [rightValue hr,indicator_of_mem hr,indicator_of_notMem hl,zero_sub]
    by_cases hl : z ∈ L
    · rw [leftValue hl,indicator_of_mem hl,indicator_of_notMem hr,sub_zero]
    have ne : F z ≠ 0 := by rw [curve] at hz; exact hz
    have pos := ne.lt_or_gt.resolve_left fun h => (negative.mpr h).elim hr hl
    rw [exteriorValue pos,indicator_of_notMem hr,indicator_of_notMem hl,sub_zero]
  have iR : Integrable (R.indicator fun _ => (1:ℂ)) :=
    (integrable_indicator_iff openR.measurableSet).mpr (integrableOn_const (by rw [areaR]; finiteness))
  have iL : Integrable (L.indicator fun _ => (1:ℂ)) :=
    (integrable_indicator_iff openL.measurableSet).mpr (integrableOn_const (by rw [areaL]; finiteness))
  refine ⟨(iL.sub iR).congr ae.symm, ?_⟩
  rw [integral_congr_ae ae, integral_sub iL iR, integral_indicator_const _ openL.measurableSet,
    integral_indicator_const _ openR.measurableSet, cancellation]
  simp [Measure.real,areaL,areaR]

/-- The area of the two bounded components does not equal the absolute line integral. -/
theorem witness :
    ContDiff ℝ ⊤ γ ∧ Function.Periodic γ (2*π) ∧ Closed γ 0 (2*π) ∧ γ 0 = γ π ∧
    (∀ t, HasDerivAt (fun s => (γ s).im) (Real.cos (2*t)) t) ∧
    J = {z | z.im ^ 2 = z.re ^ 2 * (1-z.re ^ 2)} ∧
    {U ∈ components Jᶜ | Bornology.IsBounded U} = {R,L} ∧
    enclosed J = R ∪ L ∧ Disjoint R L ∧
    volume R = ENNReal.ofReal (2/3) ∧ volume L = ENNReal.ofReal (2/3) ∧
    volume (enclosed J) = ENNReal.ofReal (4/3) ∧ signed = 0 ∧
    |signed| ≠ volume.real (enclosed J) ∧
    (∀ z ∈ R, W z = -1) ∧ (∀ z ∈ L, W z = 1) ∧
    (∀ z, 0 < F z → W z = 0) ∧ Integrable W ∧ (∫ z, W z) = (signed : ℂ) := by
  have area : volume (enclosed J) = ENNReal.ofReal (4/3) := by rw [unionEq,both]
  refine ⟨smooth,?_,closed,by simp [γ],?_,?_,exactComponents,unionEq,separate,
    areaR,areaL,area,cancellation,?_,fun _ h => rightValue h,fun _ h => leftValue h,
    fun _ h => exteriorValue h,signs⟩
  · intro t; simp [γ,Real.sin_add_two_pi,Real.cos_add_two_pi]
  · intro t; simp only [Shared.im]; exact dy t
  · rw [curve]; simp [F,sub_eq_zero]
  · norm_num [cancellation,Measure.real,area]
end
end Arche.Lessons.Astra.GeoCurvesCurves2.Eight

