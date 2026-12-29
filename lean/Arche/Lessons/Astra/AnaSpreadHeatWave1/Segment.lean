import Arche.Lessons.Potential.Disc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

open MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Segment
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open Arche.Lessons.Potential.Disc

def ell (t : ℝ) := log |2 * sin (t / 2)|

lemma periodic : Function.Periodic ell (2 * π) := by
  intro t
  simp [ell, show (t + 2 * π) / 2 = t / 2 + π by ring, sin_add_pi]

lemma shift (a : ℝ) :
    IntervalIntegrable (fun t => ell (t + a)) volume 0 (2 * π) ∧
    (∫ t in (0 : ℝ)..2*π, ell (t+a)) = ∫ t in (0 : ℝ)..2*π, ell t := by
  have hi : IntervalIntegrable ell volume 0 (2 * π) := by
    have h : ell = fun t => log ‖1 - ex t‖ := by
      funext t
      rw [norm_sub_rev, ex, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
      rfl
    rw [h]
    exact oneIntegrable
  constructor
  · simpa using (periodic.intervalIntegrable₀ (by positivity) hi (0+a) (2*π+a)).comp_add_right a
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π)]
  simpa using periodic.intervalIntegral_add_eq a 0

lemma off (a : ℝ) : ∀ᵐ t : ℝ, 2 * sin ((t + a) / 2) ≠ 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    ((countable_range (fun n : ℤ => 2 * (n * π) - a)).measure_zero volume)] with t ht eq
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left two_ne_zero)
  exact ht ⟨n, by linarith⟩

lemma zero : (∫ t in (0 : ℝ)..2*π, ell t) = 0 := by
  have hi : IntervalIntegrable ell volume 0 (2 * π) := by simpa using (shift 0).1
  have eq : ∀ᵐ t : ℝ, ell (2*t) = ell t + ell (t+π) := by
    filter_upwards [off 0, off π] with t h k
    rw [add_zero] at h
    unfold ell
    rw [← log_mul (abs_ne_zero.mpr h) (abs_ne_zero.mpr k), ← abs_mul,
      show (t+π)/2 = t/2 + π/2 by ring, sin_add_pi_div_two,
      show 2*t/2 = 2*(t/2) by ring, sin_two_mul]
    ring_nf
  have e := intervalIntegral.integral_congr_ae (a := (0:ℝ)) (b := 2*π)
    (f := fun t => ell (2*t)) (g := fun t => ell t + ell (t+π))
    (eq.mono fun t h _ => h)
  have d := periodic.intervalIntegrable₀ (by positivity) hi (2*π) (2*π+2*π)
  have q := periodic.intervalIntegral_add_eq (2*π) 0
  rw [zero_add] at q
  rw [intervalIntegral.integral_add hi (shift π).1, (shift π).2,
    intervalIntegral.integral_comp_mul_left ell two_ne_zero, mul_zero, show (2:ℝ)*(2*π) = 2*π+2*π by ring,
    ← intervalIntegral.integral_add_adjacent_intervals hi d, q, smul_eq_mul] at e
  linarith

lemma trig (a : ℝ) : ∀ᵐ t : ℝ, cos a ≠ cos t ∧
    log (1 / |cos a - cos t|) = log 2 - (ell (t + -a) + ell (t + a)) := by
  filter_upwards [off (-a), off a] with t h k
  have e : cos a - cos t = 2 * sin ((t + -a)/2) * (2 * sin ((t+a)/2)) / 2 := by
    rw [← neg_sub, Real.cos_sub_cos, sub_eq_add_neg]
    ring
  constructor
  · exact sub_ne_zero.mp (e.symm ▸ div_ne_zero (mul_ne_zero h k) two_ne_zero)
  rw [one_div, log_inv, log_abs, e, log_div (mul_ne_zero h k) two_ne_zero, log_mul h k]
  simp only [ell, log_abs]
  ring

def K := Complex.ofReal '' Icc (-1) 1
lemma compact : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
lemma neK : K.Nonempty := (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)).image _

def proj (z : ℂ) := (z.re : ℂ)
def μ := (unif 1).map proj
lemma mp : Measurable proj := by unfold proj; fun_prop
instance : IsProbabilityMeasure μ := by unfold μ; exact ⟨by rw [Measure.map_apply mp .univ, preimage_univ, measure_univ]⟩

def ray (t : ℝ) := (cos t : ℂ)
lemma mr : Measurable ray := by unfold ray; fun_prop
lemma angular : μ = (ENNReal.ofReal (2*π))⁻¹ •
    (volume.restrict (Ioc 0 (2*π))).map ray := by
  rw [μ, unif, Measure.map_smul, Measure.map_map mp (pMeas 1)]
  simp only [Function.comp_def, Complex.ofReal_one, one_mul, proj, ex, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re]
  · rfl
  exact mp.aemeasurable

lemma onK : OnSet K μ := by
  rw [OnSet, angular, smul_apply, Measure.map_apply mr compact.measurableSet.compl]
  have e : ray ⁻¹' Kᶜ = ∅ := eq_empty_iff_forall_notMem.mpr fun t h =>
    h ⟨cos t, ⟨neg_one_le_cos t, cos_le_one t⟩, rfl⟩
  simp [e]

lemma value (x : ℂ) (hx : x ∈ K) : (∀ᵐ y ∂μ, x ≠ y) ∧
    Integrable (fun y => log (1/‖x-y‖)) μ ∧ (∫ y, log (1/‖x-y‖) ∂μ) = log 2 := by
  obtain ⟨s,hs,rfl⟩ := hx
  let a := arccos s
  have e : cos a = s := cos_arccos hs.1 hs.2
  let g := fun y : ℂ => log (1 / ‖(s:ℂ) - y‖)
  have m : Measurable g := by unfold g; fun_prop
  have eq : ∀ᵐ t : ℝ, g (ray t) = log 2 - (ell (t + -a) + ell (t + a)) := by
    filter_upwards [trig a] with t h
    simpa only [g, ray, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, e] using h.2
  have p : (0:ℝ) < 2*π := by positivity
  have i := (shift (-a)).1.add (shift a).1
  change _ ∧ Integrable g μ ∧ (∫ y, g y ∂μ) = log 2
  rw [angular]
  refine ⟨Measure.ae_smul_measure ?_ _, ?_, ?_⟩
  · refine (ae_map_iff mr.aemeasurable (show MeasurableSet {y : ℂ | (s:ℂ) ≠ y} from
      (measurableSet_eq_fun (measurable_const (a := (s:ℂ))) measurable_id).compl)).mpr ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [trig a] with t h
    simpa only [ray, e, ne_eq, Complex.ofReal_inj] using h.1
  · refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p).ne')
    rw [integrable_map_measure m.aestronglyMeasurable mr.aemeasurable]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le p.le).mp
      ((intervalIntegrable_const (c := log 2)).sub i)).congr (ae_restrict_of_ae (eq.mono fun t h => h.symm))
  rw [integral_smul_measure, integral_map mr.aemeasurable m.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le p.le, ENNReal.toReal_inv, ENNReal.toReal_ofReal p.le,
    smul_eq_mul, intervalIntegral.integral_congr_ae (eq.mono fun t h _ => h),
    intervalIntegral.integral_sub intervalIntegrable_const i, intervalIntegral.integral_const,
    intervalIntegral.integral_add (shift (-a)).1 (shift a).1, (shift (-a)).2, (shift a).2,
    zero, smul_eq_mul]
  simp only [sub_zero, add_zero]
  field_simp

/-- Translate the bounded-below kernel before applying Tonelli, as for the disc. -/
lemma mixed (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : OnSet K ν) :
    I ν μ = ((log 2 : ℝ) : EReal) := by
  have hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 2 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have aD : ∀ᵐ y ∂μ, y ∈ K := by rw [ae_iff]; exact onK
  have aν : ∀ᵐ x ∂ν, x ∈ K := by rw [ae_iff]; exact hν
  have inner (x : ℂ) (hx : x ∈ K) : ∫⁻ y, L 2 x y ∂μ =
      ENNReal.ofReal (Real.log 2 + Real.log 2) := by
    obtain ⟨offDiag, i, v⟩ := value x hx
    have a : ∀ᵐ y ∂μ, L 2 x y =
        ENNReal.ofReal (Real.log 2 + Real.log (1 / ‖x - y‖)) ∧
        0 ≤ Real.log 2 + Real.log (1 / ‖x - y‖) := by
      filter_upwards [offDiag, aD] with y ne hy
      have pd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
      have e : Real.log (2 / ‖x - y‖) = Real.log 2 + Real.log (1 / ‖x - y‖) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; ring
      rw [← e]
      exact ⟨by simp [L, ne], Real.log_nonneg ((one_le_div pd).mpr (hR x hx y hy))⟩
    have i2 : Integrable (fun y => Real.log 2 + Real.log (1 / ‖x - y‖)) μ :=
      (integrable_const _).add i
    rw [lintegral_congr_ae (a.mono fun y h => h.1),
      ← ofReal_integral_eq_lintegral_ofReal i2 (a.mono fun y h => h.2),
      integral_add (integrable_const _) i, v]
    simp
  have j : J 2 ν μ = ENNReal.ofReal (Real.log 2 + Real.log 2) := by
    rw [J, lintegral_prod _ (LMeas _).aemeasurable, lintegral_congr_ae (aν.mono inner)]
    simp
  have nn : 0 ≤ Real.log 2 + Real.log 2 := by
    exact add_nonneg (log_nonneg one_le_two) (log_nonneg one_le_two)
  rw [translate hν onK (by positivity) hR, j, EReal.coe_ennreal_ofReal, max_eq_left nn,
    ← EReal.coe_sub]
  congr 1; ring

lemma minimum : V K = ↑(log 2) := by
  refine le_antisymm (sInf_le ⟨μ, inferInstance, onK, mixed μ onK⟩) (le_sInf ?_)
  rintro _ ⟨ν, p, h, rfl⟩
  by_cases fin : I ν ν = ⊤
  · rw [fin]; exact le_top
  obtain ⟨_,_,he⟩ := energy compact neK ν μ h onK
  obtain ⟨_,le,_⟩ := he fin (by rw [mixed μ onK]; exact EReal.coe_ne_top _)
  rw [mixed μ onK, mixed ν h, show (2:EReal) = ((2:ℝ):EReal) from rfl, ← EReal.coe_mul] at le
  lift I ν ν to ℝ using ⟨fin, notBot compact h h⟩ with i
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at le
  rw [EReal.coe_le_coe_iff]
  linarith

lemma half : cap K = 1/2 := by
  rw [cap, minimum, ← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    exp_neg, exp_log (by norm_num), one_div]

open Polynomial.Chebyshev in
lemma density (f : ℝ → ℝ) (mf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    (∫ z, f z.re ∂μ) = ∫ x in Ioo (-1:ℝ) 1, f x * (1 / (π * √(1-x^2))) := by
  let g := fun t => f (cos t)
  have mg : Measurable g := mf.comp Real.continuous_cos.measurable
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := by
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun mg.aestronglyMeasurable ?_
    filter_upwards with t
    simpa [Real.norm_eq_abs] using hb (cos t)
  have h : (∫ t in (0:ℝ)..2*π, g t) = 2 * (∫ t in (0:ℝ)..π, g t) := by
    have e := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π) g (2*π)
    rw [sub_zero, show 2*π-π=π by ring] at e
    have eq : (fun t => g (2*π-t)) = g := by
      funext t
      simp [g, Real.cos_two_pi_sub]
    rw [eq] at e
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 π) (hi π _), ← e, two_mul]
  have m : Measurable fun z : ℂ => f z.re := by fun_prop
  rw [angular, integral_smul_measure, integral_map mr.aemeasurable m.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π), ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp only [ray, Complex.ofReal_re]
  rw [h, ← integral_measureT_eq_integral_cos (f := f), integral_measureT,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  rw [← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  simp only [one_div, mul_inv_rev, Real.sqrt_inv]
  field_simp

lemma rotateLe {u : ℂ} (hu : ‖u‖ = 1) {A : Set ℂ} (hA : IsCompact A) (ha : A.Nonempty) :
    V ((u * ·) '' A) ≤ V A := by
  obtain ⟨ν,p,h,e⟩ := attained hA ha
  have c : Continuous (u * ·) := by fun_prop
  have m := c.measurable
  have on : OnSet ((u * ·) '' A) (ν.map (u * ·)) := by
    rw [OnSet, Measure.map_apply m (hA.image c).measurableSet.compl]
    exact measure_mono_null (show (u * ·) ⁻¹' ((u * ·) '' A)ᶜ ⊆ Aᶜ from
      fun _ hx h' => hx (mem_image_of_mem _ h')) h
  have nz : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  refine sInf_le ⟨_, inferInstance, on, Eq.trans ?_ e⟩
  unfold I
  rw [Measure.map_prod_map _ _ m m, lintegral_map kerMeas.ereal_toENNReal (m.prodMap m),
    lintegral_map (show Measurable fun p : ℂ × ℂ =>
      (-Arche.Lessons.Potential.Energy.ker p.1 p.2).toENNReal from
      kerMeas.neg.ereal_toENNReal) (m.prodMap m)]
  simp only [Arche.Lessons.Potential.Energy.ker, Prod.map_fst, Prod.map_snd,
    mul_right_inj' nz, ← mul_sub, norm_mul, hu, one_mul]

lemma rotate {u : ℂ} (hu : ‖u‖ = 1) : cap ((u * ·) '' K) = 1/2 := by
  have b := rotateLe (u := u⁻¹) (by simp [hu]) (compact.image (show Continuous (u * ·) by
    fun_prop)) (neK.image _)
  have nz : u ≠ 0 := by intro h; simp [h] at hu
  rw [image_image, show (fun x : ℂ => u⁻¹ * (u * x)) = id by ext; simp [nz], image_id] at b
  unfold cap
  rw [le_antisymm (rotateLe hu compact neK) b]
  exact half

lemma length (a b : ℂ) : cap (segment ℝ a b) = dist a b / 4 := by
  by_cases h : b = a
  · subst b
    rw [segment_same, dist_self, zero_div]
    exact (capacity isCompact_singleton (singleton_nonempty a)).2.2.2.1 (countable_singleton a)
  let r := ‖b-a‖ / 2
  have p : 0 < r := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  let u := (b-a) / ↑‖b-a‖
  have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self nz]
  have sc : (r:ℂ) * u = (b-a)/2 := by
    unfold r u
    push_cast
    have hn := Complex.ofReal_ne_zero.mpr nz
    field_simp
  have eq : segment ℝ a b = sim ((a+b)/2) r '' ((u * ·) '' K) := by
    rw [segment_eq_image, K, image_image, image_image]
    ext z
    constructor
    · rintro ⟨t,⟨h0,h1⟩,rfl⟩
      refine ⟨2*t-1, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [sim]
      rw [← mul_assoc (r:ℂ), sc, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    rintro ⟨t,⟨h0,h1⟩,rfl⟩
    refine ⟨(t+1)/2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [sim]
    rw [← mul_assoc (r:ℂ), sc, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have c : Continuous (u * ·) := by fun_prop
  rw [eq, capSim (compact.image c) (neK.image _) _ p, rotate hu, dist_comm, dist_eq_norm]
  unfold r
  ring

/-- The density statement uses all measurable tests bounded by one, in particular
indicators of arbitrary Borel sets. The final equality includes degenerate segments. -/
theorem certificate :
    cap K = 1/2 ∧
    (∀ σ, Uniform 1 σ → Equilibrium K (σ.map proj) ∧
      ∀ f : ℝ → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        (∫ z, f z.re ∂(σ.map proj)) = ∫ x in Ioo (-1:ℝ) 1, f x * (1 / (π * √(1-x^2)))) ∧
    ∀ a b : ℂ, cap (segment ℝ a b) = dist a b / 4 := by
  refine ⟨half, fun σ hs => ?_, length⟩
  rw [eqUnif hs]
  have e : I μ μ = V K := (mixed μ onK).trans minimum.symm
  refine ⟨⟨⟨inferInstance, onK, e⟩, ?_⟩, density⟩
  intro ν p h v
  exact unique compact neK (by rw [minimum]; exact EReal.coe_ne_top _) ν μ h onK v e

end Arche.Lessons.Astra.AnaSpreadHeatWave1.Segment
