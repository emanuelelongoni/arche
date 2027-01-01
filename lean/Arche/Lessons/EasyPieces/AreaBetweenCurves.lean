import Mathlib

/-! Certificate of `ana.lebesgue.change-of-variables/between-curves`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

open MeasureTheory Set Real
open scoped ENNReal Topology

namespace Arche.Lessons.EasyPieces.AreaBetweenCurves

noncomputable section

/-- The region with x,y > 0 between xy = 1 and xy = 3, and between y = x and y = e^2 x.
Closed boundary inequalities are used; this does not change its Lebesgue area. -/
def region : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ 1 ≤ z.1 * z.2 ∧ z.1 * z.2 ≤ 3 ∧
       z.1 ≤ z.2 ∧ z.2 ≤ Real.exp 2 * z.1}

/-- The parameter rectangle in (p,t) coordinates, p = xy and t = log(y/x). -/
def rect : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 2

/-- The parameter rectangle in (p,q) coordinates, p = xy and q = y/x. -/
def rectQ : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) 3 ×ˢ Set.Icc (1 : ℝ) (Real.exp 2)

/-- The parametrization (p,t) ↦ (sqrt p * exp(-t/2), sqrt p * exp(t/2)). -/
def coordT (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt z.1 * Real.exp ((-1 / 2 : ℝ) * z.2),
   Real.sqrt z.1 * Real.exp ((1 / 2 : ℝ) * z.2))

/-- Explicit derivative of `coordT`. -/
def fderivCoordT (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.exp ((-1 / 2 : ℝ) * p.2) * (1 / (2 * Real.sqrt p.1)),
       Real.sqrt p.1 * (Real.exp ((-1 / 2 : ℝ) * p.2) * (-1 / 2));
       Real.exp ((1 / 2 : ℝ) * p.2) * (1 / (2 * Real.sqrt p.1)),
       Real.sqrt p.1 * (Real.exp ((1 / 2 : ℝ) * p.2) * (1 / 2))]).toContinuousLinearMap

lemma coordT_pos {p t : ℝ} (hp : 0 < p) :
    0 < (coordT (p, t)).1 ∧ 0 < (coordT (p, t)).2 := by
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  constructor <;> dsimp [coordT] <;> positivity

lemma coordT_fst_mul_snd (p t : ℝ) (hp : 0 ≤ p) :
    (coordT (p, t)).1 * (coordT (p, t)).2 = p := by
  dsimp [coordT]
  have he : Real.exp ((-1 / 2 : ℝ) * t) * Real.exp ((1 / 2 : ℝ) * t) = 1 := by
    rw [← Real.exp_add]
    have h : (-1 / 2 : ℝ) * t + (1 / 2 : ℝ) * t = 0 := by ring
    rw [h, Real.exp_zero]
  calc
    Real.sqrt p * Real.exp ((-1 / 2 : ℝ) * t) *
        (Real.sqrt p * Real.exp ((1 / 2 : ℝ) * t))
        = (Real.sqrt p * Real.sqrt p) *
          (Real.exp ((-1 / 2 : ℝ) * t) * Real.exp ((1 / 2 : ℝ) * t)) := by ring
    _ = p * 1 := by rw [Real.mul_self_sqrt hp, he]
    _ = p := by ring

lemma coordT_snd_div_fst {p t : ℝ} (hp : 0 < p) :
    (coordT (p, t)).2 / (coordT (p, t)).1 = Real.exp t := by
  dsimp [coordT]
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [mul_div_mul_left _ _ hsp]
  rw [← Real.exp_sub]
  congr 1
  ring

lemma hasFDerivAt_coordT (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasFDerivAt coordT (fderivCoordT p) p := by
  unfold fderivCoordT coordT
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hsqrt : HasFDerivAt (fun z : ℝ × ℝ => Real.sqrt z.1)
      ((1 / (2 * Real.sqrt p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa using (hasFDerivAt_fst (p := p) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sqrt hp.ne'
  have hlin1 : HasFDerivAt (fun z : ℝ × ℝ => (-1 / 2 : ℝ) * z.2)
      (((-1 / 2 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa using (hasFDerivAt_snd (p := p) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (-1 / 2 : ℝ)
  have hlin2 : HasFDerivAt (fun z : ℝ × ℝ => (1 / 2 : ℝ) * z.2)
      (((1 / 2 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa using (hasFDerivAt_snd (p := p) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (1 / 2 : ℝ)
  have hexp1 : HasFDerivAt (fun z : ℝ × ℝ => Real.exp ((-1 / 2 : ℝ) * z.2))
      (Real.exp ((-1 / 2 : ℝ) * p.2) • ((-1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hlin1.exp
  have hexp2 : HasFDerivAt (fun z : ℝ × ℝ => Real.exp ((1 / 2 : ℝ) * z.2))
      (Real.exp ((1 / 2 : ℝ) * p.2) • ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hlin2.exp
  have hx := hsqrt.mul hexp1
  have hy := hsqrt.mul hexp2
  convert! HasFDerivAt.prodMk (𝕜 := ℝ) hx hy using 2
  all_goals simp [smul_smul, add_comm]

lemma det_fderivCoordT (p : ℝ × ℝ) (hp : 0 < p.1) :
    (fderivCoordT p).det = (1 / 2 : ℝ) := by
  unfold fderivCoordT
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  have hsp : Real.sqrt p.1 ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hprod : Real.exp (-(p.2 / 2)) * Real.exp (p.2 / 2) = 1 := by
    rw [← Real.exp_add]
    have h : -(p.2 / 2) + p.2 / 2 = 0 := by ring
    rw [h, Real.exp_zero]
  field_simp [hsp]
  rw [hprod]
  norm_num

lemma coordT_image_rect : coordT '' rect = region := by
  ext z
  constructor
  · rintro ⟨⟨p, t⟩, hpt, rfl⟩
    simp only [rect, Set.mem_prod, Set.mem_Icc] at hpt
    rcases hpt with ⟨⟨hp1, hp3⟩, ht0, ht2⟩
    have hp : 0 < p := by linarith
    have hpos := coordT_pos (p := p) (t := t) hp
    have hprod := coordT_fst_mul_snd p t hp.le
    have hratio := coordT_snd_div_fst (p := p) (t := t) hp
    refine ⟨hpos.1, hpos.2, ?_, ?_, ?_, ?_⟩
    · rw [hprod]; exact hp1
    · rw [hprod]; exact hp3
    · have hge : 1 ≤ (coordT (p, t)).2 / (coordT (p, t)).1 := by
        rw [hratio]
        simpa using (Real.exp_le_exp.mpr ht0)
      simpa using (le_div_iff₀ hpos.1).mp hge
    · have hle : (coordT (p, t)).2 / (coordT (p, t)).1 ≤ Real.exp 2 := by
        rw [hratio]
        exact Real.exp_le_exp.mpr ht2
      exact (div_le_iff₀ hpos.1).mp hle
  · intro hz
    rcases hz with ⟨hxpos, hypos, hp1, hp3, hxy, hye⟩
    let p : ℝ := z.1 * z.2
    let t : ℝ := Real.log (z.2 / z.1)
    have hpgt : 0 < p := mul_pos hxpos hypos
    have hqpos : 0 < z.2 / z.1 := div_pos hypos hxpos
    have hqge1 : 1 ≤ z.2 / z.1 := (le_div_iff₀ hxpos).mpr (by simpa using hxy)
    have hqle : z.2 / z.1 ≤ Real.exp 2 := (div_le_iff₀ hxpos).mpr hye
    have ht0 : 0 ≤ t := Real.log_nonneg hqge1
    have ht2 : t ≤ 2 := by
      dsimp [t]
      calc
        Real.log (z.2 / z.1) ≤ Real.log (Real.exp 2) := Real.log_le_log hqpos hqle
        _ = 2 := Real.log_exp 2
    refine ⟨(p, t), ?_, ?_⟩
    · simp only [rect, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨hp1, hp3⟩, ht0, ht2⟩
    · have hx'pos : 0 < (coordT (p, t)).1 := (coordT_pos (p := p) (t := t) hpgt).1
      have hy'pos : 0 < (coordT (p, t)).2 := (coordT_pos (p := p) (t := t) hpgt).2
      have hprod' : (coordT (p, t)).1 * (coordT (p, t)).2 = z.1 * z.2 := by
        dsimp [p]
        exact coordT_fst_mul_snd (z.1 * z.2) t hpgt.le
      have hratio' : (coordT (p, t)).2 / (coordT (p, t)).1 = z.2 / z.1 := by
        dsimp [t]
        rw [coordT_snd_div_fst hpgt]
        exact Real.exp_log hqpos
      have hx2 : (coordT (p, t)).1 ^ 2 = z.1 ^ 2 := by
        calc
          (coordT (p, t)).1 ^ 2 =
              ((coordT (p, t)).1 * (coordT (p, t)).2) /
                ((coordT (p, t)).2 / (coordT (p, t)).1) := by
            field_simp [hx'pos.ne', hy'pos.ne']
          _ = (z.1 * z.2) / (z.2 / z.1) := by rw [hprod', hratio']
          _ = z.1 ^ 2 := by
            field_simp [hxpos.ne', hypos.ne']
      have hx'eq : (coordT (p, t)).1 = z.1 := by
        rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hx2 with h | h
        · exact h
        · linarith
      have hy'eq : (coordT (p, t)).2 = z.2 := by
        have h := hprod'
        rw [hx'eq] at h
        exact mul_left_cancel₀ hxpos.ne' h
      exact Prod.ext hx'eq hy'eq

lemma coordT_injOn_rect : Set.InjOn coordT rect := by
  intro z hz z' hz' hEq
  simp only [rect, Set.mem_prod, Set.mem_Icc] at hz hz'
  have hz1 : 0 < z.1 := by linarith [hz.1]
  have hz1' : 0 < z'.1 := by linarith [hz'.1]
  have hmul : z.1 = z'.1 := by
    have h1 := coordT_fst_mul_snd z.1 z.2 hz1.le
    have h2 := coordT_fst_mul_snd z'.1 z'.2 hz1'.le
    have h : (coordT z).1 * (coordT z).2 = (coordT z').1 * (coordT z').2 := by rw [hEq]
    rw [h1, h2] at h
    exact h
  have hdiv : Real.exp z.2 = Real.exp z'.2 := by
    have h1 := coordT_snd_div_fst hz1 (t := z.2)
    have h2 := coordT_snd_div_fst hz1' (t := z'.2)
    have h : (coordT z).2 / (coordT z).1 = (coordT z').2 / (coordT z').1 := by rw [hEq]
    rw [h1, h2] at h
    exact h
  have ht : z.2 = z'.2 := Real.exp_injective hdiv
  exact Prod.ext hmul ht

/-- The area of the region is 2. -/
theorem area_region : volume region = ENNReal.ofReal 2 := by
  have hs : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc
  have hdiff : ∀ x ∈ rect, HasFDerivWithinAt coordT (fderivCoordT x) rect x := by
    intro x hx
    simp only [rect, Set.mem_prod, Set.mem_Icc] at hx
    exact (hasFDerivAt_coordT x (by linarith [hx.1.1])).hasFDerivWithinAt
  calc
    volume region = volume (coordT '' rect) := by rw [coordT_image_rect]
    _ = ∫⁻ x in coordT '' rect, (1 : ℝ≥0∞) := by simp
    _ = ∫⁻ x in rect, ENNReal.ofReal |(fderivCoordT x).det| * 1 := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hdiff coordT_injOn_rect
        (fun _ => (1 : ℝ≥0∞))]
    _ = ∫⁻ x in rect, ENNReal.ofReal (1 / 2 : ℝ) := by
      apply setLIntegral_congr_fun hs
      intro x hx
      simp only [rect, Set.mem_prod, Set.mem_Icc] at hx
      have hdet : (fderivCoordT x).det = (1 / 2 : ℝ) := det_fderivCoordT x (by linarith [hx.1.1])
      change ENNReal.ofReal |(fderivCoordT x).det| * 1 = ENNReal.ofReal (1 / 2 : ℝ)
      rw [hdet]
      norm_num
    _ = ENNReal.ofReal (1 / 2 : ℝ) * volume rect := by
      rw [setLIntegral_const]
    _ = ENNReal.ofReal 2 := by
      simp only [rect, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.Measure.prod_prod, Real.volume_Icc]
      rw [← mul_assoc]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1 / 2) * (3 - 1))]
      norm_num

/-! The coordinates p = xy, q = y/x and the Jacobian factor 1/(2q). -/

/-- The inverse coordinate map (p,q) ↦ (sqrt(p/q), sqrt(p q)). -/
def coordQ (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (z.1 / z.2), Real.sqrt (z.1 * z.2))

def logCoord (z : ℝ × ℝ) : ℝ × ℝ := (z.1, Real.log z.2)

def fderivLogCoord (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1, 0; 0, 1 / z.2]).toContinuousLinearMap

lemma hasFDerivAt_logCoord (z : ℝ × ℝ) (hz : z.2 ≠ 0) :
    HasFDerivAt logCoord (fderivLogCoord z) z := by
  unfold fderivLogCoord logCoord
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hfst : HasFDerivAt (fun x : ℝ × ℝ => x.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst (p := z) (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  have hlog : HasFDerivAt (fun x : ℝ × ℝ => Real.log x.2)
      ((1 / z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    simpa [Function.comp_def, one_div] using (Real.hasDerivAt_log hz).comp_hasFDerivAt z
      (hasFDerivAt_snd (p := z) (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  convert! hfst.prodMk hlog using 2
  all_goals simp

lemma det_fderivLogCoord (z : ℝ × ℝ) :
    (fderivLogCoord z).det = 1 / z.2 := by
  unfold fderivLogCoord
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

lemma coordT_logCoord_apply {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    coordT (logCoord (p, q)) = coordQ (p, q) := by
  dsimp [coordT, logCoord, coordQ]
  have hspos1 : 0 < Real.sqrt p * Real.exp ((-1 / 2 : ℝ) * Real.log q) := by positivity
  have hspos2 : 0 < Real.sqrt p * Real.exp ((1 / 2 : ℝ) * Real.log q) := by positivity
  have hneg : (Real.exp ((-1 / 2 : ℝ) * Real.log q)) ^ 2 = q⁻¹ := by
    rw [sq, ← Real.exp_add]
    have harg : (-1 / 2 : ℝ) * Real.log q + (-1 / 2 : ℝ) * Real.log q = -Real.log q := by ring
    rw [harg, Real.exp_neg, Real.exp_log hq]
  have hpos : (Real.exp ((1 / 2 : ℝ) * Real.log q)) ^ 2 = q := by
    rw [sq, ← Real.exp_add]
    have harg : (1 / 2 : ℝ) * Real.log q + (1 / 2 : ℝ) * Real.log q = Real.log q := by ring
    rw [harg, Real.exp_log hq]
  apply Prod.ext
  · symm
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hspos1]
    calc
      (Real.sqrt p * Real.exp ((-1 / 2 : ℝ) * Real.log q)) *
          (Real.sqrt p * Real.exp ((-1 / 2 : ℝ) * Real.log q))
          = (Real.sqrt p * Real.sqrt p) *
            (Real.exp ((-1 / 2 : ℝ) * Real.log q)) ^ 2 := by ring
      _ = p * q⁻¹ := by rw [Real.mul_self_sqrt hp.le, hneg]
      _ = p / q := by ring
  · symm
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hspos2]
    calc
      (Real.sqrt p * Real.exp ((1 / 2 : ℝ) * Real.log q)) *
          (Real.sqrt p * Real.exp ((1 / 2 : ℝ) * Real.log q))
          = (Real.sqrt p * Real.sqrt p) * (Real.exp ((1 / 2 : ℝ) * Real.log q)) ^ 2 := by ring
      _ = p * q := by rw [Real.mul_self_sqrt hp.le, hpos]

/-- For p = xy and q = y/x, the inverse-coordinate Jacobian is 1/(2q). -/
lemma det_fderiv_coordQ (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (fderiv ℝ coordQ (p, q)).det = 1 / (2 * q) := by
  let L1 : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderivCoordT (p, Real.log q)
  let L2 : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderivLogCoord (p, q)
  have hlog : HasFDerivAt logCoord L2 (p, q) := hasFDerivAt_logCoord (p, q) hq.ne'
  have hcompT : HasFDerivAt (coordT ∘ logCoord) (L1.comp L2) (p, q) :=
    (hasFDerivAt_coordT (p, Real.log q) hp).comp (p, q) hlog
  have hEventually : coordT ∘ logCoord =ᶠ[𝓝 (p, q)] coordQ := by
    filter_upwards [show {z : ℝ × ℝ | (0 : ℝ) < z.1} ∈ 𝓝 (p, q) from
        (isOpen_lt continuous_const continuous_fst).mem_nhds (by simpa using hp),
      show {z : ℝ × ℝ | (0 : ℝ) < z.2} ∈ 𝓝 (p, q) from
        (isOpen_lt continuous_const continuous_snd).mem_nhds (by simpa using hq)] with z hz1 hz2
    simpa [Function.comp_def] using coordT_logCoord_apply hz1 hz2
  have hcoordQ : HasFDerivAt coordQ (L1.comp L2) (p, q) :=
    hcompT.congr_of_eventuallyEq hEventually.symm
  rw [hcoordQ.fderiv]
  have hdetcomp : (L1.comp L2).det = L1.det * L2.det :=
    LinearMap.det_comp (L1 : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (L2 : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
  rw [hdetcomp]
  have hdet1 : L1.det = (1 / 2 : ℝ) := det_fderivCoordT (p, Real.log q) hp
  have hdet2 : L2.det = 1 / q := det_fderivLogCoord (p, q)
  rw [hdet1, hdet2]
  field_simp [hq.ne']

lemma logCoord_image_rectQ : logCoord '' rectQ = rect := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [rectQ, rect, Set.mem_prod, Set.mem_Icc] at hx ⊢
    rcases hx with ⟨⟨hp1, hp3⟩, hq1, hq2⟩
    refine ⟨⟨hp1, hp3⟩, ?_, ?_⟩
    · exact Real.log_nonneg hq1
    · calc
        Real.log x.2 ≤ Real.log (Real.exp 2) :=
          Real.log_le_log (by linarith [hq1]) hq2
        _ = 2 := Real.log_exp 2
  · rintro hz
    simp only [rect, Set.mem_prod, Set.mem_Icc] at hz
    rcases hz with ⟨⟨hp1, hp3⟩, ht0, ht2⟩
    refine ⟨(z.1, Real.exp z.2), ?_, ?_⟩
    · simp only [rectQ, Set.mem_prod, Set.mem_Icc]
      refine ⟨⟨hp1, hp3⟩, ?_, ?_⟩
      · simpa using (Real.exp_le_exp.mpr ht0)
      · exact Real.exp_le_exp.mpr ht2
    · exact Prod.ext rfl (Real.log_exp z.2)

lemma coordQ_image_rectQ : coordQ '' rectQ = region := by
  have hEqOn : Set.EqOn (coordT ∘ logCoord) coordQ rectQ := by
    intro z hz
    simp only [rectQ, Set.mem_prod, Set.mem_Icc] at hz
    have hp : 0 < z.1 := by linarith [hz.1.1]
    have hq : 0 < z.2 := by linarith [hz.2.1]
    simpa [Function.comp_def] using coordT_logCoord_apply hp hq
  have himage : coordQ '' rectQ = (coordT ∘ logCoord) '' rectQ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hEqOn hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hEqOn hx).symm⟩
  have hcompImage : (coordT ∘ logCoord) '' rectQ = coordT '' (logCoord '' rectQ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨logCoord x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himage, hcompImage, logCoord_image_rectQ, coordT_image_rect]

/-! Evaluation of the integral in the explanation. -/

lemma log_image_Icc_one_exp_two :
    Real.log '' Set.Icc (1 : ℝ) (Real.exp 2) = Set.Icc (0 : ℝ) 2 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Set.mem_Icc] at hx ⊢
    constructor
    · exact Real.log_nonneg hx.1
    · calc
        Real.log x ≤ Real.log (Real.exp 2) := Real.log_le_log (by linarith [hx.1]) hx.2
        _ = 2 := Real.log_exp 2
  · intro hy
    simp only [Set.mem_Icc] at hy
    refine ⟨Real.exp y, ?_, Real.log_exp y⟩
    simp only [Set.mem_Icc]
    constructor
    · have h : (0 : ℝ) ≤ y := hy.1
      simpa using (Real.exp_le_exp.mpr h)
    · exact Real.exp_le_exp.mpr hy.2

lemma lintegral_inv_Icc_one_exp_two :
    ∫⁻ q in Set.Icc (1 : ℝ) (Real.exp 2), ENNReal.ofReal (1 / q) = ENNReal.ofReal 2 := by
  have hs : MeasurableSet (Set.Icc (1 : ℝ) (Real.exp 2)) := measurableSet_Icc
  have hderiv : ∀ x ∈ Set.Icc (1 : ℝ) (Real.exp 2),
      HasDerivWithinAt Real.log (1 / x) (Set.Icc (1 : ℝ) (Real.exp 2)) x := by
    intro x hx
    simp only [Set.mem_Icc] at hx
    simpa [one_div] using (Real.hasDerivAt_log (by linarith [hx.1])).hasDerivWithinAt
  have hmono : MonotoneOn Real.log (Set.Icc (1 : ℝ) (Real.exp 2)) := by
    intro x hx y hy hxy
    exact Real.log_le_log (by linarith [hx.1]) hxy
  have h := lintegral_deriv_eq_volume_image_of_monotoneOn hs hderiv hmono
  rw [log_image_Icc_one_exp_two, Real.volume_Icc] at h
  simpa using h

/-- The iterated integral in the explanation equals 2. -/
lemma integral_factor_rectangle :
    ∫⁻ z in rectQ, ENNReal.ofReal (1 / (2 * z.2)) = ENNReal.ofReal 2 := by
  change ∫⁻ z in Set.Icc (1 : ℝ) 3 ×ˢ Set.Icc (1 : ℝ) (Real.exp 2),
      ENNReal.ofReal (1 / (2 * z.2)) = ENNReal.ofReal 2
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from
    MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
  rw [MeasureTheory.setLIntegral_prod]
  · have hinner : ∫⁻ q in Set.Icc (1 : ℝ) (Real.exp 2),
          ENNReal.ofReal (1 / (2 * q)) = (1 : ℝ≥0∞) := by
      have hpoint : ∀ q ∈ Set.Icc (1 : ℝ) (Real.exp 2),
          ENNReal.ofReal (1 / (2 * q)) =
            ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / q) := by
        intro q hq
        simp only [Set.mem_Icc] at hq
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1
        field_simp [show q ≠ 0 by linarith [hq.1]]
      calc
        ∫⁻ q in Set.Icc (1 : ℝ) (Real.exp 2), ENNReal.ofReal (1 / (2 * q))
            = ∫⁻ q in Set.Icc (1 : ℝ) (Real.exp 2),
                ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / q) := by
              exact setLIntegral_congr_fun measurableSet_Icc hpoint
        _ = ENNReal.ofReal (1 / 2 : ℝ) *
              ∫⁻ q in Set.Icc (1 : ℝ) (Real.exp 2), ENNReal.ofReal (1 / q) := by
              rw [MeasureTheory.lintegral_const_mul'']
              exact (Measurable.ennreal_ofReal (measurable_const.div measurable_id)).aemeasurable
        _ = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal 2 := by
              rw [lintegral_inv_Icc_one_exp_two]
        _ = 1 := by
              rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              norm_num
    simp_rw [hinner]
    rw [setLIntegral_const]
    simp only [Real.volume_Icc]
    norm_num
  · exact (Measurable.ennreal_ofReal
      (measurable_const.div (measurable_const.mul measurable_snd))).aemeasurable

/-- Main statement. -/
theorem main :
    volume region = ENNReal.ofReal 2 ∧
    volume region =
      ∫⁻ z in rectQ, ENNReal.ofReal (1 / (2 * z.2)) ∧
    coordQ '' rectQ = region ∧
    (∀ p q : ℝ, 0 < p → 0 < q → (fderiv ℝ coordQ (p, q)).det = 1 / (2 * q)) ∧
    (∫⁻ z in rectQ, ENNReal.ofReal (1 / (2 * z.2)) = ENNReal.ofReal 2) := by
  have harea : volume region = ENNReal.ofReal 2 := area_region
  have hint : ∫⁻ z in rectQ, ENNReal.ofReal (1 / (2 * z.2)) = ENNReal.ofReal 2 :=
    integral_factor_rectangle
  refine ⟨harea, ?_, coordQ_image_rectQ, ?_, hint⟩
  · rw [harea, hint]
  · intro p q hp hq
    exact det_fderiv_coordQ p q hp hq

end

end Arche.Lessons.EasyPieces.AreaBetweenCurves
