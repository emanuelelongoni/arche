import Arche.Lessons.Potential.Disc

open MeasureTheory Set Filter Real Metric
open scoped Topology ENNReal ComplexConjugate
open Arche.Lessons.Potential.Energy
open Arche.Lessons.Potential.Capacity
open Arche.Lessons.Potential.Disc

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle2.Capacity

private def U := {w : ℂ | ‖w‖ = 1}
private def shadow (a b w : ℂ) := a + (b-a)/4 * (2+w+conj w)

private theorem image (a b : ℂ) : shadow a b '' U = segment ℝ a b := by
  rw [segment_eq_image']
  have he (z : ℂ) (t : ℝ) (h : z.re = 2*t-1) :
      shadow a b z = a + t • (b-a) := by
    have hz : z + conj z = ((2*t-1 : ℝ):ℂ) * 2 := by
      apply Complex.ext <;> simp [h] <;> ring
    unfold shadow
    rw [add_assoc,hz,Complex.real_smul]
    push_cast
    ring
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq hz
    exact ⟨(z.re+1)/2,⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩,
      (he z _ (by ring)).symm⟩
  · rintro ⟨t,ht,rfl⟩
    let z : ℂ := ⟨2*t-1, √(1-(2*t-1)^2)⟩
    refine ⟨z,?_,he z t rfl⟩
    change ‖z‖ = 1
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (2*t-1)*(2*t-1) + √(1-(2*t-1)^2)*√(1-(2*t-1)^2) = _
    rw [Real.mul_self_sqrt (by nlinarith [ht.1,ht.2])]
    ring

private theorem chord_product (a b z w : ℂ) (hz : z ∈ U) (hw : w ∈ U) :
    ‖shadow a b z - shadow a b w‖ = ‖b-a‖ / 4 * (‖z-w‖ * ‖conj z-w‖) := by
  have hz' : z * conj z = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,show ‖z‖ = 1 from hz]; simp
  have hw' : w * conj w = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,show ‖w‖ = 1 from hw]; simp
  have he : (shadow a b z - shadow a b w) * w = -((b-a)/4 * ((z-w)*(conj z-w))) := by
    unfold shadow
    linear_combination ((b-a)/4)*hz' - ((b-a)/4)*hw'
  rw [← mul_one ‖shadow a b z - shadow a b w‖, ← (show ‖w‖ = 1 from hw), ← norm_mul, he,
    norm_neg,norm_mul,norm_mul,norm_div]
  norm_num

private lemma charge : ∀ᵐ z ∂unif 1, z ∈ U := by
  rw [ae_iff]
  exact (unifUniform zero_lt_one).2.1

private lemma potential (z : ℂ) (hz : z ∈ U) :
    (∫⁻ w, L 2 z w ∂unif 1) = ENNReal.ofReal (Real.log 2) := by
  obtain ⟨hi,he⟩ := partA zero_lt_one (show ‖z‖ ≤ 1 from le_of_eq hz)
  have h : ∀ᵐ w ∂unif 1, L 2 z w =
      ENNReal.ofReal (Real.log 2 + Real.log (1/‖z-w‖)) ∧
      0 ≤ Real.log 2 + Real.log (1/‖z-w‖) := by
    filter_upwards [charge,noAtom zero_lt_one z] with w hw hn
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    rw [← Real.log_mul (by norm_num) (by positivity),mul_one_div]
    exact ⟨by simp [L,hn], Real.log_nonneg ((one_le_div hp).mpr
      ((norm_sub_le z w).trans (by rw [show ‖w‖ = 1 from hw,show ‖z‖ = 1 from hz];norm_num)))⟩
  have hi' : Integrable (fun w => Real.log 2 + Real.log (1/‖z-w‖)) (unif 1) :=
    (integrable_const _).add hi
  rw [lintegral_congr_ae (h.mono fun _ h => h.1),
      ← ofReal_integral_eq_lintegral_ofReal hi' (h.mono fun _ h => h.2),
      integral_add (integrable_const _) hi, he]
  simp

private def projected (a b : ℂ) := (unif 1).map (shadow a b)

private lemma sm (a b : ℂ) : Measurable (shadow a b) := by unfold shadow; fun_prop

private instance (a b : ℂ) : IsProbabilityMeasure (projected a b) :=
  Measure.isProbabilityMeasure_map (sm a b).aemeasurable

private lemma supported (a b : ℂ) : OnSet (segment ℝ a b) (projected a b) := by
  rw [OnSet,projected,Measure.map_apply (sm a b) (isCompact_segment ℝ a b).measurableSet.compl]
  refine measure_mono_null ?_ (show unif 1 Uᶜ = 0 from (unifUniform zero_lt_one).2.1)
  intro z hz h
  apply hz
  rw [← image]
  exact mem_image_of_mem _ h

private lemma split_kernel (a b : ℂ) (hp : 0 < ‖b-a‖) (z : ℂ) (hz : z ∈ U) :
    ∀ᵐ w ∂unif 1, L ‖b-a‖ (shadow a b z) (shadow a b w) = L 2 z w + L 2 (conj z) w := by
  have hz' : conj z ∈ U := by change ‖conj z‖ = 1; rw [Complex.norm_conj];exact hz
  filter_upwards [charge,noAtom zero_lt_one z,noAtom zero_lt_one (conj z)] with w hw h1 h2
  have p1 := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have p2 := norm_pos_iff.mpr (sub_ne_zero.mpr h2)
  have hn : shadow a b z ≠ shadow a b w := by
    apply sub_ne_zero.mp
    rw [← norm_pos_iff, chord_product a b z w hz hw]
    positivity
  have nn (v : ℂ) (hv : v ∈ U) (h : 0 < ‖v-w‖) : 0 ≤ Real.log (2/‖v-w‖) :=
    Real.log_nonneg ((one_le_div h).mpr ((norm_sub_le v w).trans
      (by rw [show ‖v‖ = 1 from hv, show ‖w‖ = 1 from hw]; norm_num)))
  simp only [L,hn,h1,h2,ite_false]
  rw [← ENNReal.ofReal_add (nn z hz p1) (nn _ hz' p2), ← Real.log_mul (by positivity)
    (by positivity), chord_product a b z w hz hw]
  congr 2
  field_simp
  <;> ring

private lemma mix (a b : ℂ) (hp : 0 < ‖b-a‖) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : OnSet (segment ℝ a b) μ) : I μ (projected a b) = ((Real.log (4/‖b-a‖) : ℝ) : EReal) := by
  have hm (x : ℂ) (r : ℝ) : Measurable (L r x) := (LMeas r).comp
    (measurable_const.prodMk measurable_id)
  have hi (x : ℂ) (hx : x ∈ segment ℝ a b) :
      ∫⁻ y, L ‖b-a‖ x y ∂projected a b = ENNReal.ofReal (Real.log 4) := by
    rw [← image] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    have hz' : conj z ∈ U := by change ‖conj z‖ = 1; rw [Complex.norm_conj];exact hz
    rw [projected,lintegral_map (hm _ _) (sm _ _), lintegral_congr_ae (split_kernel a b hp z hz),
      lintegral_add_left (hm _ _),potential z hz,potential _ hz', ← ENNReal.ofReal_add
        (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num)),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have ha : ∀ᵐ x ∂μ, x ∈ segment ℝ a b := by rw [ae_iff]; exact hμ
  have hj : J ‖b-a‖ μ (projected a b) = ENNReal.ofReal (Real.log 4) := by
    rw [J, lintegral_prod _ (LMeas _).aemeasurable, lintegral_congr_ae (ha.mono hi)]
    simp
  have hR : ∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ a b, ‖x-y‖ ≤ ‖b-a‖ := by
    rw [segment_eq_image']
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [add_sub_add_left_eq_sub, ← sub_smul,norm_smul,Real.norm_eq_abs]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  rw [translate hμ (supported a b) hp hR,hj,EReal.coe_ennreal_ofReal,
    max_eq_left (Real.log_nonneg (by norm_num)), ← EReal.coe_sub,Real.log_div (by norm_num) hp.ne']

