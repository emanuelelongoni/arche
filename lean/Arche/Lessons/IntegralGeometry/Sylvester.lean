import Arche.Lessons.IntegralGeometry.SylvesterTriangle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Four random points (`geo.integral.sylvester`): the disc, part (c), and the three parts together
-/

namespace Arche.Lessons.IntegralGeometry.Sylvester
open Set Real MeasureTheory Lines Body SharedB ProbabilityTheory SylvesterSides
open LineMeasure (coord coord_mem mk_coord coord_mk measurable_coord)
open Santalo (through two_points ofReal_interval)
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

/-- The closed unit disc. -/
def B : Set Plane := Metric.closedBall 0 1

lemma isBody_B : IsBody B := isBody_closedBall 0 1

lemma interior_B : (interior B).Nonempty :=
  ⟨0,by rw [B,interior_closedBall _ one_ne_zero]; simp⟩

lemma volume_B : volume B = ENNReal.ofReal π := by
  have := A_closedBall 0 zero_le_one
  rw [one_pow,mul_one] at this
  rw [← ofReal_A isBody_B,B,this]

/-! ### Step 4: chords and segments of the disc -/

lemma chart_mem_B (θ p t : ℝ) : chart θ p t ∈ B ↔ p^2+t^2 ≤ 1 := by
  have h : ‖chart θ p t‖^2 = p^2+t^2 := by
    rw [norm_sq]
    simp only [chart,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,u_zero,u_one,cos_add_pi_div_two,
      sin_add_pi_div_two]
    linear_combination (p^2+t^2)*sin_sq_add_cos_sq θ
  rw [B,mem_closedBall_zero_iff,← h]
  constructor
  · intro h; nlinarith [norm_nonneg (chart θ p t)]
  · intro h; nlinarith [norm_nonneg (chart θ p t)]

/-- The chord at the distance `|p|` has the length `2√(1-p²)`. -/
lemma chord (θ p : ℝ) : volume (slice B θ p) = ENNReal.ofReal (2*√(1-p^2)) := by
  rcases le_or_gt (p^2) 1 with h|h
  · have e : slice B θ p = Icc (-√(1-p^2)) (√(1-p^2)) := by
      ext t
      change chart θ p t ∈ B ↔ _
      rw [chart_mem_B,mem_Icc,← abs_le,← sqrt_sq_eq_abs,sqrt_le_sqrt_iff (by linarith)]
      constructor <;> intro h <;> linarith
    rw [e,volume_Icc]; congr 1; ring
  · have e : slice B θ p = ∅ := by
      ext t
      change chart θ p t ∈ B ↔ _
      rw [chart_mem_B]
      constructor
      · intro h; nlinarith [sq_nonneg t]
      · intro h; exact absurd h (notMem_empty _)
    rw [e,sqrt_eq_zero_of_nonpos (by linarith)]; simp

/-- The area of the part of the disc with `⟨x,u_θ⟩ ≤ p`, for `|p| ≤ 1`. -/
def seg (p : ℝ) : ℝ := ∫ q in (-1:ℝ)..p, 2*√(1-q^2)

lemma continuous_chord : Continuous fun q : ℝ => 2*√(1-q^2) := by fun_prop

lemma continuous_seg : Continuous seg := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (continuous_chord.integral_hasStrictDerivAt (-1) p).hasDerivAt.continuousAt

lemma area_seg (θ : ℝ) {p : ℝ} (hp : -1 ≤ p) :
    A (B ∩ {z | ⟪z,u θ⟫ < p}) = seg p := by
  have hm : MeasurableSet (B ∩ {z : Plane | ⟪z,u θ⟫ < p}) :=
    isBody_B.measurableSet.inter (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have e : volume (B ∩ {z : Plane | ⟪z,u θ⟫ < p}) = ENNReal.ofReal (seg p) := by
    rw [← lintegral_indicator_one hm,lintegral_chart θ (measurable_one.indicator hm)]
    have h (q : ℝ) : ∫⁻ t, (B ∩ {z : Plane | ⟪z,u θ⟫ < p}).indicator (1 : Plane → ℝ≥0∞) (chart θ q t) =
        (Iio p).indicator (fun q => ENNReal.ofReal (2*√(1-q^2))) q := by
      by_cases hq : q < p
      · rw [indicator_of_mem (show q ∈ Iio p from hq),← chord θ q]
        have hs : MeasurableSet (slice B θ q) :=
          (isometry_chart θ q).continuous.measurable isBody_B.measurableSet
        rw [← lintegral_indicator_one hs]
        apply lintegral_congr
        intro t
        by_cases ht : chart θ q t ∈ B
        · rw [indicator_of_mem (show t ∈ slice B θ q from ht),indicator_of_mem]
          · rfl
          · exact ⟨ht,by rw [mem_ofPred_eq,inner_chart]; exact hq⟩
        · rw [indicator_of_notMem (show t ∉ slice B θ q from ht),indicator_of_notMem
            (show chart θ q t ∉ B ∩ {z | ⟪z,u θ⟫ < p} from fun h => ht h.1)]
      · rw [indicator_of_notMem (show q ∉ Iio p from hq)]
        refine (lintegral_congr fun t => ?_).trans lintegral_zero
        apply indicator_of_notMem
        rintro ⟨_,h⟩
        rw [mem_ofPred_eq,inner_chart] at h
        exact hq h
    simp_rw [h]
    rw [lintegral_indicator measurableSet_Iio,seg,← ofReal_interval hp continuous_chord
      (fun _ _ => by positivity),← setLIntegral_congr Ico_ae_eq_Icc,
      ← lintegral_indicator measurableSet_Iio,← lintegral_indicator measurableSet_Ico]
    apply lintegral_congr
    intro q
    by_cases h1 : q < p
    · by_cases h2 : -1 ≤ q
      · rw [indicator_of_mem (show q ∈ Iio p from h1),indicator_of_mem (show q ∈ Ico (-1) p from ⟨h2,h1⟩)]
      · rw [indicator_of_mem (show q ∈ Iio p from h1),indicator_of_notMem (show q ∉ Ico (-1) p from fun h => h2 h.1),
          sqrt_eq_zero_of_nonpos (by nlinarith)]; simp
    · rw [indicator_of_notMem (show q ∉ Iio p from h1),indicator_of_notMem (show q ∉ Ico (-1) p from fun h => h1 h.2)]
  have h0 : 0 ≤ seg p := intervalIntegral.integral_nonneg hp fun _ _ => by positivity
  rw [A,e,ENNReal.toReal_ofReal h0]

lemma cos_eq {ψ : ℝ} (h : ψ ∈ Icc (-(π/2)) (π/2)) : √(1-sin ψ^2) = cos ψ := by
  rw [← cos_sq',sqrt_sq (cos_nonneg_of_mem_Icc h)]

/-- In the coordinate `p = sin ψ` the area is `ψ + π/2 + sin ψ cos ψ`. -/
lemma seg_sin {ψ : ℝ} (h : ψ ∈ Icc (-(π/2)) (π/2)) : seg (sin ψ) = ψ + π/2 + sin ψ*cos ψ := by
  have e := intervalIntegral.integral_comp_mul_deriv (a := -(π/2)) (b := ψ)
    (f := sin) (f' := cos) (g := fun q => 2*√(1-q^2)) (fun x _ => hasDerivAt_sin x)
    continuous_cos.continuousOn continuous_chord
  rw [sin_neg,sin_pi_div_two] at e
  rw [seg,← e]
  have e2 : ∫ x in (-(π/2))..ψ, ((fun q => 2*√(1-q^2)) ∘ sin) x * cos x =
      ∫ x in (-(π/2))..ψ, 2*cos x^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h.1] at hx
    simp only [Function.comp]
    rw [cos_eq ⟨hx.1,hx.2.trans h.2⟩]; ring
  rw [e2,intervalIntegral.integral_const_mul,integral_cos_sq,cos_neg,cos_pi_div_two,sin_neg]
  ring

/-- `F(1-F)` for the line with the coordinate `p`. -/
def f (p : ℝ) : ℝ := seg p/π*(1-seg p/π)

lemma continuous_f : Continuous f :=
  (continuous_seg.div_const π).mul (continuous_const.sub (continuous_seg.div_const π))

/-- `F(1-F)` as a function of the line. -/
def G (l : Line) : ℝ≥0∞ := ENNReal.ofReal (f (coord l).2)

lemma measurable_G : Measurable G :=
  (continuous_f.measurable.comp (measurable_snd.comp measurable_coord)).ennreal_ofReal

lemma A_B : A B = π := by rw [A,volume_B,ENNReal.toReal_ofReal pi_pos.le]

lemma share_disc {x y : Plane} (hx : x ∈ B) (h : x ≠ y) :
    share B x y * (1 - share B x y) = f (coord (through x y)).2 := by
  obtain ⟨θ,p,e⟩ : ∃ θ p, (θ,p) = coord (through x y) := ⟨_,_,rfl⟩
  have e' : through x y = mk θ p := by
    have := mk_coord (through x y)
    rw [← e] at this; exact this.symm
  have hm := Santalo.mem_through h
  rw [e'] at hm
  obtain ⟨h1,h2⟩ := hm
  change _ ∈ lineSet θ p at h1 h2
  rw [lineSet_eq_range] at h1 h2
  obtain ⟨t,rfl⟩ := h1
  obtain ⟨s,rfl⟩ := h2
  rw [← e]
  change chart θ p t ∈ B at hx
  change share B (chart θ p t) (chart θ p s) * _ = f p
  have hp : -1 ≤ p := by
    have := (chart_mem_B θ p t).mp hx
    nlinarith [sq_nonneg t]
  have hts : t ≠ s := by rintro rfl; exact h rfl
  have part {t s : ℝ} (h : t < s) : share B (chart θ p t) (chart θ p s) = seg p/π := by
    have e : {z | 0 < dt (chart θ p t) (chart θ p s) z} = {z | ⟪z,u θ⟫ < p} := by
      ext z
      rw [mem_ofPred_eq,dt_chart,mem_ofPred_eq,mul_pos_iff_of_pos_left (sub_pos.mpr h),sub_pos]
    rw [share,e,area_seg θ hp,A_B]
  change share B (chart θ p t) (chart θ p s) * (1 - share B (chart θ p t) (chart θ p s)) = f p
  rcases lt_or_gt_of_ne hts with h|h
  · rw [part h,f]
  · rw [share_symm isBody_B interior_B,part h,f]

/-! ### Step 5: the integrals -/

lemma cos_four : ∫ ψ in (-(π/2))..(π/2), cos ψ^4 = 3*π/8 := by
  have h2 := integral_cos_pow (a := -(π/2)) (b := π/2) (n := 0)
  have h4 := integral_cos_pow (a := -(π/2)) (b := π/2) (n := 2)
  norm_num at h2 h4
  rw [h4,h2]; ring

lemma cos_six : ∫ ψ in (-(π/2))..(π/2), cos ψ^6 = 5*π/16 := by
  have h6 := integral_cos_pow (a := -(π/2)) (b := π/2) (n := 4)
  norm_num at h6
  rw [h6,cos_four]; ring

lemma cos_eight : ∫ ψ in (-(π/2))..(π/2), cos ψ^8 = 35*π/128 := by
  have h8 := integral_cos_pow (a := -(π/2)) (b := π/2) (n := 6)
  norm_num at h8
  rw [h8,cos_six]; ring

lemma part_one : ∫ ψ in (-(π/2))..(π/2), ψ^2*cos ψ^4 = π^3/32-π/4+π/64 := by
  let W : ℝ → ℝ := fun ψ => ψ^3/8+ψ^2*(sin (2*ψ)/4+sin (4*ψ)/32)+ψ*(cos (2*ψ)/4+cos (4*ψ)/64)-
    sin (2*ψ)/8-sin (4*ψ)/256
  have hd (ψ : ℝ) : HasDerivAt W (ψ^2*cos ψ^4) ψ := by
    have h2 : HasDerivAt (fun x : ℝ => 2*x) 2 ψ := by simpa using (hasDerivAt_id ψ).const_mul 2
    have h4 : HasDerivAt (fun x : ℝ => 4*x) 4 ψ := by simpa using (hasDerivAt_id ψ).const_mul 4
    have s2 := h2.sin; have s4 := h4.sin; have c2 := h2.cos; have c4 := h4.cos
    have := ((((hasDerivAt_pow 3 ψ).div_const 8).add
      ((hasDerivAt_pow 2 ψ).mul ((s2.div_const 4).add (s4.div_const 32)))).add
      ((hasDerivAt_id ψ).mul ((c2.div_const 4).add (c4.div_const 64)))).sub (s2.div_const 8)
      |>.sub (s4.div_const 256)
    refine this.congr_deriv ?_
    have e4 : cos (4*ψ) = 2*cos (2*ψ)^2-1 := by rw [← cos_two_mul]; ring_nf
    have e2 := cos_two_mul ψ
    simp only [Pi.add_apply,id]
    push_cast
    rw [e4,e2]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [W]
  rw [show 2*(π/2) = π by ring,show 4*(π/2) = 2*π by ring,show 2*(-(π/2)) = -π by ring,
    show 4*(-(π/2)) = -(2*π) by ring,sin_neg,sin_neg,cos_neg,cos_neg,sin_pi,cos_pi,sin_two_pi,cos_two_pi]
  ring

lemma part_two : ∫ ψ in (-(π/2))..(π/2), 2*(ψ*sin ψ*cos ψ^5) = 5*π/48 := by
  have hd (ψ : ℝ) : HasDerivAt (fun ψ => -(ψ*cos ψ^6/3)) (2*(ψ*sin ψ*cos ψ^5) - cos ψ^6/3) ψ := by
    refine ((((hasDerivAt_id ψ).mul ((hasDerivAt_cos ψ).pow 6)).div_const 3).neg).congr_deriv ?_
    simp only [id]; push_cast; simp; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(π/2)) (b := π/2) (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_div,cos_six,
    cos_neg,cos_pi_div_two] at h
  norm_num at h ⊢
  linarith

lemma part_three : ∫ ψ in (-(π/2))..(π/2), sin ψ^2*cos ψ^6 = 5*π/128 := by
  have e : (fun ψ => sin ψ^2*cos ψ^6) = fun ψ => cos ψ^6-cos ψ^8 := by
    funext ψ; rw [sin_sq]; ring
  rw [e,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),cos_six,cos_eight]
  ring

/-- The integral `J` of the text. -/
lemma J_eq : ∫ ψ in (-(π/2))..(π/2), (ψ+sin ψ*cos ψ)^2*cos ψ^4 = π^3/32-35*π/384 := by
  have e : (fun ψ => (ψ+sin ψ*cos ψ)^2*cos ψ^4) = fun ψ =>
      ψ^2*cos ψ^4+2*(ψ*sin ψ*cos ψ^5)+sin ψ^2*cos ψ^6 := by funext ψ; ring
  rw [e,intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    part_one,part_two,part_three]
  ring

/-- The integral over the coordinate `p`, with `p = sin ψ`. -/
lemma int_p : ∫ p in (-1:ℝ)..1, (2*√(1-p^2))^3*f p = π/2+35/(48*π) := by
  have e := intervalIntegral.integral_comp_mul_deriv (a := -(π/2)) (b := π/2)
    (f := sin) (f' := cos) (g := fun p => (2*√(1-p^2))^3*f p) (fun x _ => hasDerivAt_sin x)
    continuous_cos.continuousOn ((continuous_chord.pow 3).mul continuous_f)
  rw [sin_neg,sin_pi_div_two] at e
  rw [← e]
  have hp := pi_pos
  have e2 : ∫ x in (-(π/2))..(π/2), ((fun p => (2*√(1-p^2))^3*f p) ∘ sin) x * cos x =
      ∫ x in (-(π/2))..(π/2), (2*cos x^4 - 8/π^2*((x+sin x*cos x)^2*cos x^4)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    simp only [Function.comp,f]
    rw [cos_eq hx,seg_sin hx]
    field_simp
    ring
  rw [e2,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,cos_four,J_eq]
  field_simp
  ring

lemma f_nonneg {p : ℝ} (h : p ∈ Icc (-1:ℝ) 1) : 0 ≤ f p := by
  have h1 := area_seg 0 h.1
  have h2 : A (B ∩ {z | ⟪z,u 0⟫ < p}) ≤ π := by
    rw [← A_B]; exact A_mono inter_subset_left isBody_B
  have h3 := A_nonneg (B ∩ {z | ⟪z,u 0⟫ < p})
  rw [h1] at h2 h3
  have := div_nonneg h3 pi_pos.le
  have := (div_le_one pi_pos).mpr h2
  exact mul_nonneg (by assumption) (by linarith)

/-- The mean of `F(1-F)` for the disc, from the mean values for random chords. -/
theorem mean_B : mean B = 1/6+35/(144*π^2) := by
  have hs := measurable_share isBody_B interior_B
  have hF : Measurable fun q : Plane × Plane => share B q.1 q.2 * (1 - share B q.1 q.2) :=
    hs.mul (measurable_const.sub hs)
  have nn (q : Plane × Plane) : 0 ≤ share B q.1 q.2 * (1 - share B q.1 q.2) := by
    obtain ⟨h0,h1⟩ := share_mem isBody_B interior_B q.1 q.2
    exact mul_nonneg h0 (by linarith)
  have hB := isBody_B.measurableSet
  have hν : (ν B).prod (ν B) = (ENNReal.ofReal (1/π^2)) • ((volume.restrict B).prod (volume.restrict B)) := by
    rw [ν,ProbabilityTheory.cond,volume_B,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
      ← ENNReal.ofReal_inv_of_pos pi_pos,← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp
  rw [mean,integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall nn) hF.aestronglyMeasurable,
    hν,lintegral_smul_measure,lintegral_prod _ hF.ennreal_ofReal.aemeasurable]
  have e1 : ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (share B x y * (1 - share B x y)) =
      ∫⁻ x in B, ∫⁻ y in B, G (through x y) := by
    apply setLIntegral_congr_fun hB
    intro x hx
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with y hy
    rw [share_disc hx hy.symm]; rfl
  have hσG : Measurable fun l => σ B l^3 * G l := ((measurable_σ hB).pow_const 3).mul measurable_G
  have e2 : ∫⁻ l, σ B l^3 * G l ∂μ = ENNReal.ofReal (π*(π/2+35/(48*π))) := by
    rw [lintegral_μ hσG]
    have h (θ : ℝ) (hθ : θ ∈ Ico 0 π) : ∫⁻ p, σ B (mk θ p)^3 * G (mk θ p) =
        ENNReal.ofReal (π/2+35/(48*π)) := by
      have e (p : ℝ) : σ B (mk θ p)^3 * G (mk θ p) =
          (Icc (-1:ℝ) 1).indicator (fun p => ENNReal.ofReal ((2*√(1-p^2))^3*f p)) p := by
        rw [σ_mk,chord,G,coord_mk hθ,← ENNReal.ofReal_pow (by positivity)]
        by_cases hp : p ∈ Icc (-1:ℝ) 1
        · rw [indicator_of_mem hp,ENNReal.ofReal_mul (by positivity)]
        · rw [indicator_of_notMem hp,sqrt_eq_zero_of_nonpos]
          · simp
          · rw [mem_Icc,← abs_le,not_le] at hp
            have := (one_lt_sq_iff_one_lt_abs p).mpr hp
            linarith
      simp_rw [e]
      rw [lintegral_indicator measurableSet_Icc,ofReal_interval (f := fun p => (2*√(1-p^2))^3*f p)
        (by norm_num) ((continuous_chord.pow 3).mul continuous_f)
        (fun p hp => mul_nonneg (by positivity) (f_nonneg hp)),int_p]
    rw [setLIntegral_congr_fun measurableSet_Ico h,setLIntegral_const,volume_Ico,sub_zero,
      ENNReal.ofReal_mul pi_pos.le,mul_comm]
  rw [e1,two_points isBody_B measurable_G,e2,smul_eq_mul]
  have h3 : (3:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/3) := by
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have hp := pi_pos
  rw [h3,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 4 → Ω → Plane}

/-- Certifies part (c) of `geo.integral.sylvester.proof`: in a disc `p(K) = 35/(12π²)`. -/
theorem disc {c : Plane} {R : ℝ} (hR : 0 < R)
    (hU : ∀ i, pdf.IsUniform (X i) (Metric.closedBall c R) P volume) (hX : iIndepFun X P) :
    P.real {ω | inner fun i => X i ω} = 35/(12*π^2) := by
  let φ : Plane ≃ᵃ[ℝ] Plane := (LinearEquiv.smulOfNeZero ℝ Plane R hR.ne').toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Plane c)
  have e : Metric.closedBall c R = φ '' B := by
    have h (x : Plane) : φ x = c + R • x := rfl
    ext z
    simp only [B,mem_image,h,Metric.mem_closedBall,dist_eq_norm,sub_zero]
    constructor
    · intro hz
      refine ⟨R⁻¹ • (z-c),?_,?_⟩
      · rw [norm_smul,norm_inv,Real.norm_of_nonneg hR.le,inv_mul_le_one₀ hR]; exact hz
      · rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]; abel
    · rintro ⟨x,hx,rfl⟩
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
      nlinarith [norm_nonneg x]
  rw [e] at hU
  rw [sides hU hX (SylvesterTriangle.isBody_image φ isBody_B) (SylvesterTriangle.interior_image φ interior_B),
    SylvesterTriangle.mean_image φ isBody_B interior_B,mean_B]
  have hp := pi_pos
  field_simp
  ring

/-- Certifies `geo.integral.sylvester.proof`, all three parts: `X 0, …, X 3` are independent and
uniform in `K`, and `inner` is the event that one of them lies in the convex hull of the other
three. -/
theorem sylvester (hX : iIndepFun X P) :
    (∀ K : Set Plane, IsBody K → (interior K).Nonempty →
      (∀ i, pdf.IsUniform (X i) K P volume) → ∀ i j : Fin 4, i ≠ j →
      P.real {ω | ∃ i, X i ω ∈ convexHull ℝ ((fun j => X j ω) '' {i}ᶜ)} =
        12 * ∫ ω, share K (X i ω) (X j ω) * (1 - share K (X i ω) (X j ω)) ∂P - 2) ∧
    (∀ a b c : Plane, AffineIndependent ℝ ![a,b,c] →
      (∀ i, pdf.IsUniform (X i) (convexHull ℝ {a,b,c}) P volume) →
      P.real {ω | ∃ i, X i ω ∈ convexHull ℝ ((fun j => X j ω) '' {i}ᶜ)} = 1/3) ∧
    (∀ (c : Plane) (R : ℝ), 0 < R → (∀ i, pdf.IsUniform (X i) (Metric.closedBall c R) P volume) →
      P.real {ω | ∃ i, X i ω ∈ convexHull ℝ ((fun j => X j ω) '' {i}ᶜ)} = 35/(12*π^2)) := by
  refine ⟨fun K hK hi hU i j hij => ?_,fun a b c h hU => SylvesterTriangle.triangle h hU hX,
    fun c R hR hU => disc hR hU hX⟩
  rw [mean_eq hU hX hK hi hij]
  exact sides hU hX hK hi

end
end Arche.Lessons.IntegralGeometry.Sylvester
