import Mathlib

/-!
Certificates for claims of the inquiry on the Riemann integral (batch Integral1): volumes by level
cuts, the two demands on an area, steps under a rising function, the area of an inverse function and
the rule with three cuts.
-/

namespace Arche.Lessons.Claims.Integral1

open MeasureTheory Set Real intervalIntegral

/-! ### Level cuts -/

/-- A body in space, the last coordinate being the height, whose level cuts between the heights
`a` and `b` have the area `A z` and are empty elsewhere. -/
lemma volume_of_cuts (s : Set ((ℝ × ℝ) × ℝ)) (hs : MeasurableSet s) (a b : ℝ) (hab : a ≤ b)
    (A : ℝ → ℝ) (hA : Continuous A) (h0 : ∀ z ∈ Icc a b, 0 ≤ A z)
    (hin : ∀ z ∈ Icc a b, volume ((fun q => (q, z)) ⁻¹' s) = ENNReal.ofReal (A z))
    (hout : ∀ z ∉ Icc a b, volume ((fun q => (q, z)) ⁻¹' s) = 0) :
    volume s = ENNReal.ofReal (∫ z in a..b, A z) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hs]
  have h1 : (fun z : ℝ => volume ((fun q => (q, z)) ⁻¹' s))
      = (Icc a b).indicator (fun z => ENNReal.ofReal (A z)) := by
    funext z
    by_cases hz : z ∈ Icc a b
    · rw [indicator_of_mem hz, hin z hz]
    · rw [indicator_of_notMem hz, hout z hz]
  rw [h1, lintegral_indicator measurableSet_Icc, integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hA.continuousOn.integrableOn_Icc]
  exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h0)

/-- The area of the ring between two circles around `0` (the inner circle counted in). -/
lemma area_ring (ρ σ : ℝ) (hσ : 0 ≤ σ) (h : σ ≤ ρ) (hρ : 0 ≤ ρ) :
    volume {q : ℝ × ℝ | σ ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ ρ ^ 2}
      = ENNReal.ofReal (π * (ρ ^ 2 - σ ^ 2)) := by
  have hpre : Complex.measurableEquivRealProd ⁻¹'
      {q : ℝ × ℝ | σ ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ ρ ^ 2}
      = Metric.closedBall (0 : ℂ) ρ \ Metric.ball 0 σ := by
    ext w
    have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_ofPred_eq, mem_sdiff,
      Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
    rw [← hn, sq_le_sq₀ hσ (norm_nonneg w), sq_le_sq₀ (norm_nonneg w) hρ, and_comm]
  have hm : MeasurableSet {q : ℝ × ℝ | σ ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ ρ ^ 2} :=
    by
      simp only [ofPred_and]
      measurability
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet, hpre,
    measure_sdiff ((Metric.ball_subset_closedBall).trans (Metric.closedBall_subset_closedBall h))
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Complex.volume_closedBall, Complex.volume_ball]
  have hc : (NNReal.pi : ENNReal) = ENNReal.ofReal π := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [hc, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_pow hσ,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  ring

lemma area_disc (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ ρ ^ 2} = ENNReal.ofReal (π * ρ ^ 2) := by
  have h := area_ring ρ 0 le_rfl hρ hρ
  have e : {q : ℝ × ℝ | (0 : ℝ) ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ ρ ^ 2}
      = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ ρ ^ 2} := by
    ext q
    simp only [mem_ofPred_eq, and_iff_right_iff_imp]
    intro _
    nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  rw [e] at h
  simpa using h

/-! ### The half ball and the cylinder without the cone -/

/-- The half ball with the radius `r`. -/
def halfBall (r : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2}

/-- The set `z² ≤ x² + y² ≤ r²` as written in the claim, with no sign condition on `z`. -/
def hollow (r : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.2 ^ 2 ≤ p.1.1 ^ 2 + p.1.2 ^ 2 ∧ p.1.1 ^ 2 + p.1.2 ^ 2 ≤ r ^ 2}

lemma cut_hollow (r z : ℝ) (hr : 0 < r) (hz : z ^ 2 ≤ r ^ 2) :
    volume ((fun q => (q, z)) ⁻¹' hollow r) = ENNReal.ofReal (π * (r ^ 2 - z ^ 2)) := by
  have hz' : |z| ≤ r := abs_le_of_sq_le_sq hz hr.le
  have h := area_ring r |z| (abs_nonneg z) hz' hr.le
  rw [sq_abs] at h
  exact h

/-- The set as written has, for `r > 0`, the volume `4/3 π r³`, not `2/3 π r³`: it reaches below
the table. -/
theorem volume_hollow (r : ℝ) (hr : 0 < r) :
    volume (hollow r) = ENNReal.ofReal (4 / 3 * π * r ^ 3) := by
  have hm : MeasurableSet (hollow r) :=
    by
      simp only [hollow, ofPred_and]
      measurability
  rw [volume_of_cuts (hollow r) hm (-r) r (by linarith) (fun z => π * (r ^ 2 - z ^ 2))
    (by fun_prop)]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_pow]
    congr 1
    simp only [smul_eq_mul]
    push_cast
    ring
  · intro z hz
    have : z ^ 2 ≤ r ^ 2 := sq_le_sq' hz.1 hz.2
    exact mul_nonneg pi_pos.le (by linarith)
  · intro z hz
    exact cut_hollow r z hr (sq_le_sq' hz.1 hz.2)
  · intro z hz
    have : (fun q => (q, z)) ⁻¹' hollow r = ∅ := by
      ext q
      simp only [mem_preimage, hollow, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      exact hz (abs_le.1 (abs_le_of_sq_le_sq (h1.trans h2) hr.le))
    rw [this, measure_empty]

/-- `cavalieri-ball`, with the second body taken above the table (`0 ≤ z`). -/
theorem cavalieri_ball_above (r : ℝ) (hr : 0 < r) :
    (∀ z, 0 ≤ z → z ≤ r →
      volume ((fun q => (q, z)) ⁻¹' halfBall r) = ENNReal.ofReal (π * (r ^ 2 - z ^ 2)) ∧
      volume ((fun q => (q, z)) ⁻¹' (hollow r ∩ {p | 0 ≤ p.2}))
        = ENNReal.ofReal (π * (r ^ 2 - z ^ 2))) ∧
    volume (halfBall r) = ENNReal.ofReal (2 / 3 * π * r ^ 3) ∧
    volume (hollow r ∩ {p | 0 ≤ p.2}) = ENNReal.ofReal (2 / 3 * π * r ^ 3) := by
  have hsq : ∀ z, 0 ≤ z → z ≤ r → z ^ 2 ≤ r ^ 2 := fun z h1 h2 => pow_le_pow_left₀ h1 h2 2
  have cut1 : ∀ z, 0 ≤ z → z ≤ r →
      volume ((fun q => (q, z)) ⁻¹' halfBall r) = ENNReal.ofReal (π * (r ^ 2 - z ^ 2)) := by
    intro z h1 h2
    have h0 : 0 ≤ r ^ 2 - z ^ 2 := by have := hsq z h1 h2; linarith
    have e : (fun q => (q, z)) ⁻¹' halfBall r
        = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ √(r ^ 2 - z ^ 2) ^ 2} := by
      ext q
      simp only [mem_preimage, halfBall, mem_ofPred_eq, sq_sqrt h0]
      constructor
      · intro h; linarith [h.1]
      · intro h; exact ⟨by linarith, h1⟩
    rw [e, area_disc _ (sqrt_nonneg _), sq_sqrt h0]
  have cut2 : ∀ z, 0 ≤ z → z ≤ r →
      volume ((fun q => (q, z)) ⁻¹' (hollow r ∩ {p | 0 ≤ p.2}))
        = ENNReal.ofReal (π * (r ^ 2 - z ^ 2)) := by
    intro z h1 h2
    have e : (fun q => (q, z)) ⁻¹' (hollow r ∩ {p | 0 ≤ p.2})
        = (fun q => (q, z)) ⁻¹' hollow r := by
      ext q
      simp [h1]
    rw [e, cut_hollow r z hr (hsq z h1 h2)]
  have hval : ∫ z in (0 : ℝ)..r, π * (r ^ 2 - z ^ 2) = 2 / 3 * π * r ^ 3 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_pow]
    simp only [smul_eq_mul]
    push_cast
    ring
  have h0 : ∀ z ∈ Icc (0 : ℝ) r, 0 ≤ π * (r ^ 2 - z ^ 2) := fun z hz =>
    mul_nonneg pi_pos.le (by have := hsq z hz.1 hz.2; linarith)
  refine ⟨fun z h1 h2 => ⟨cut1 z h1 h2, cut2 z h1 h2⟩, ?_, ?_⟩
  · have hm : MeasurableSet (halfBall r) :=
      by
      simp only [halfBall, ofPred_and]
      measurability
    rw [volume_of_cuts (halfBall r) hm 0 r hr.le (fun z => π * (r ^ 2 - z ^ 2)) (by fun_prop) h0
      (fun z hz => cut1 z hz.1 hz.2), hval]
    intro z hz
    have : (fun q => (q, z)) ⁻¹' halfBall r = ∅ := by
      ext q
      simp only [mem_preimage, halfBall, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      refine hz ⟨h2, ?_⟩
      have : z ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      exact (abs_le.1 (abs_le_of_sq_le_sq this hr.le)).2
    rw [this, measure_empty]
  · have hm : MeasurableSet (hollow r ∩ {p | 0 ≤ p.2}) :=
      by
      simp only [hollow, ofPred_and]
      measurability
    rw [volume_of_cuts _ hm 0 r hr.le (fun z => π * (r ^ 2 - z ^ 2)) (by fun_prop) h0
      (fun z hz => cut2 z hz.1 hz.2), hval]
    intro z hz
    have : (fun q => (q, z)) ⁻¹' (hollow r ∩ {p | 0 ≤ p.2}) = ∅ := by
      ext q
      simp only [mem_preimage, hollow, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2
      exact hz ⟨h2, (abs_le.1 (abs_le_of_sq_le_sq (h1.1.trans h1.2) hr.le)).2⟩
    rw [this, measure_empty]

/-- `napkin-ring`. -/
theorem napkin_ring (h R : ℝ) (h0 : 0 < h) (hR : h ≤ 2 * R) :
    volume {p : (ℝ × ℝ) × ℝ | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 ≤ R ^ 2 ∧
        R ^ 2 - h ^ 2 / 4 ≤ p.1.1 ^ 2 + p.1.2 ^ 2}
      = ENNReal.ofReal (π * h ^ 3 / 6) := by
  have hh : h ^ 2 / 4 ≤ R ^ 2 := by nlinarith
  have hm : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 ≤ R ^ 2 ∧
        R ^ 2 - h ^ 2 / 4 ≤ p.1.1 ^ 2 + p.1.2 ^ 2} :=
    by
      simp only [ofPred_and]
      measurability
  rw [volume_of_cuts _ hm (-(h / 2)) (h / 2) (by linarith) (fun z => π * (h ^ 2 / 4 - z ^ 2))
    (by fun_prop)]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_pow]
    congr 1
    simp only [smul_eq_mul]
    push_cast
    ring
  · intro z hz
    have : z ^ 2 ≤ (h / 2) ^ 2 := sq_le_sq' hz.1 hz.2
    exact mul_nonneg pi_pos.le (by nlinarith)
  · intro z hz
    have hz2 : z ^ 2 ≤ (h / 2) ^ 2 := sq_le_sq' hz.1 hz.2
    have h1 : 0 ≤ R ^ 2 - z ^ 2 := by nlinarith
    have h2 : 0 ≤ R ^ 2 - h ^ 2 / 4 := by linarith
    have e : (fun q => (q, z)) ⁻¹' {p : (ℝ × ℝ) × ℝ | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 ≤ R ^ 2 ∧
          R ^ 2 - h ^ 2 / 4 ≤ p.1.1 ^ 2 + p.1.2 ^ 2}
        = {q : ℝ × ℝ | √(R ^ 2 - h ^ 2 / 4) ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 ∧
            q.1 ^ 2 + q.2 ^ 2 ≤ √(R ^ 2 - z ^ 2) ^ 2} := by
      ext q
      simp only [mem_preimage, mem_ofPred_eq, sq_sqrt h1, sq_sqrt h2]
      constructor
      · intro hq; exact ⟨hq.2, by linarith [hq.1]⟩
      · intro hq; exact ⟨by linarith [hq.2], hq.1⟩
    rw [e, area_ring _ _ (sqrt_nonneg _) (sqrt_le_sqrt (by nlinarith)) (sqrt_nonneg _),
      sq_sqrt h1, sq_sqrt h2]
    congr 1
    ring
  · intro z hz
    have : (fun q => (q, z)) ⁻¹' {p : (ℝ × ℝ) × ℝ | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 ≤ R ^ 2 ∧
          R ^ 2 - h ^ 2 / 4 ≤ p.1.1 ^ 2 + p.1.2 ^ 2} = ∅ := by
      ext q
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      refine hz (abs_le.1 (abs_le_of_sq_le_sq ?_ (by linarith)))
      nlinarith
    rw [this, measure_empty]

/-- `two-pipes`. -/
theorem two_pipes (r : ℝ) (hr : 0 < r) :
    volume {p : (ℝ × ℝ) × ℝ | p.1.2 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2}
      = ENNReal.ofReal (16 / 3 * r ^ 3) := by
  have hm : MeasurableSet
      {p : (ℝ × ℝ) × ℝ | p.1.2 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2} :=
    by
      simp only [ofPred_and]
      measurability
  rw [volume_of_cuts _ hm (-r) r (by linarith) (fun z => 4 * (r ^ 2 - z ^ 2)) (by fun_prop)]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_pow]
    congr 1
    simp only [smul_eq_mul]
    push_cast
    ring
  · intro z hz
    have : z ^ 2 ≤ r ^ 2 := sq_le_sq' hz.1 hz.2
    linarith
  · intro z hz
    have h1 : 0 ≤ r ^ 2 - z ^ 2 := by
      have : z ^ 2 ≤ r ^ 2 := sq_le_sq' hz.1 hz.2
      linarith
    have key : ∀ x : ℝ, x ^ 2 + z ^ 2 ≤ r ^ 2 ↔
        x ∈ Icc (-√(r ^ 2 - z ^ 2)) (√(r ^ 2 - z ^ 2)) := by
      intro x
      rw [mem_Icc, ← abs_le]
      constructor
      · intro h
        exact abs_le_of_sq_le_sq (by rw [sq_sqrt h1]; linarith) (sqrt_nonneg _)
      · intro h
        have := pow_le_pow_left₀ (abs_nonneg x) h 2
        rw [sq_abs, sq_sqrt h1] at this
        linarith
    have e : (fun q => (q, z)) ⁻¹'
          {p : (ℝ × ℝ) × ℝ | p.1.2 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2}
        = Icc (-√(r ^ 2 - z ^ 2)) (√(r ^ 2 - z ^ 2))
          ×ˢ Icc (-√(r ^ 2 - z ^ 2)) (√(r ^ 2 - z ^ 2)) := by
      ext q
      rw [mem_preimage, mem_prod, mem_ofPred_eq, key, key, and_comm]
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by have := sqrt_nonneg (r ^ 2 - z ^ 2); linarith)]
    congr 1
    have := sq_sqrt h1
    nlinarith
  · intro z hz
    have : (fun q => (q, z)) ⁻¹'
        {p : (ℝ × ℝ) × ℝ | p.1.2 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2} = ∅ := by
      ext q
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 _
      refine hz (abs_le.1 (abs_le_of_sq_le_sq ?_ hr.le))
      nlinarith [sq_nonneg q.2]
    rw [this, measure_empty]

/-! ### Constancy -/

/-- A function on `[u, v]` whose increments are `o` of the step is constant. -/
lemma const_of_small_increments (D : ℝ → ℝ) (u v : ℝ) (huv : u ≤ v)
    (h : ∀ x ∈ Icc u v, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Icc u v, |y - x| < δ →
      |D y - D x| ≤ ε * |y - x|) : D v = D u := by
  have hd : ∀ x ∈ Icc u v, HasDerivWithinAt D 0 (Icc u v) x := by
    intro x hx
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := h x hx ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun y hy hy' => ?_⟩
    rw [Real.dist_eq] at hy
    simpa [Real.norm_eq_abs] using H y hy' hy
  have := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun x _ => by simp) (left_mem_Icc.2 huv) (right_mem_Icc.2 huv)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

/-- `two-demands`. -/
theorem two_demands (a b : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (I : ℝ → ℝ → ℝ)
    (hadd : ∀ u w v, a ≤ u → u ≤ w → w ≤ v → v ≤ b → I u w + I w v = I u v)
    (henc : ∀ u v m M, a ≤ u → u ≤ v → v ≤ b → (∀ x ∈ Icc u v, m ≤ f x ∧ f x ≤ M) →
      m * (v - u) ≤ I u v ∧ I u v ≤ M * (v - u)) :
    ∀ u v, a ≤ u → u ≤ v → v ≤ b → I u v = ∫ x in u..v, f x := by
  intro u v hau huv hvb
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hint : ∀ s t, s ∈ Icc u v → t ∈ Icc u v → IntervalIntegrable f volume s t := by
    intro s t hs ht
    exact ((hf.mono hsub).mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  let D : ℝ → ℝ := fun x => I u x - ∫ t in u..x, f t
  have hu : u ∈ Icc u v := left_mem_Icc.2 huv
  have hDu : D u = 0 := by
    have := hadd u u u hau le_rfl le_rfl (huv.trans hvb)
    have h0 : I u u = 0 := by linarith
    simp [D, h0]
  have hD : D v = D u := by
    refine const_of_small_increments D u v huv (fun x hx ε hε => ?_)
    obtain ⟨δ, hδ, H⟩ := Metric.continuousOn_iff.1 (hf.mono hsub) x hx (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y hy hyx => ?_⟩
    have est : ∀ s t, s ∈ Icc u v → t ∈ Icc u v → s ≤ t → (∀ z ∈ Icc s t, |z - x| < δ) →
        |D t - D s| ≤ ε * (t - s) := by
      intro s t hs ht hst hclose
      have hb : ∀ z ∈ Icc s t, f x - ε / 2 ≤ f z ∧ f z ≤ f x + ε / 2 := by
        intro z hz
        have hz' : z ∈ Icc u v := ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩
        have := H z hz' (by rw [Real.dist_eq]; exact hclose z hz)
        rw [Real.dist_eq, abs_lt] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have h1 := henc s t _ _ (hau.trans hs.1) hst (ht.2.trans hvb) hb
      have h2 : (f x - ε / 2) * (t - s) ≤ ∫ z in s..t, f z := by
        have := integral_mono_on hst intervalIntegrable_const (hint s t hs ht)
          (fun z hz => (hb z hz).1)
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
      have h3 : ∫ z in s..t, f z ≤ (f x + ε / 2) * (t - s) := by
        have := integral_mono_on hst (hint s t hs ht) intervalIntegrable_const
          (fun z hz => (hb z hz).2)
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] at this
      have h4 := hadd u s t hau hs.1 hst (ht.2.trans hvb)
      have h5 := integral_add_adjacent_intervals (hint u s hu hs) (hint s t hs ht)
      have e : D t - D s = I s t - ∫ z in s..t, f z := by
        simp only [D]; linarith
      rw [e, abs_le]
      constructor <;> nlinarith [h1.1, h1.2]
    rcases le_total x y with hxy | hyx'
    · have := est x y hx hy hxy (fun z hz => by
        rw [abs_of_nonneg (by linarith [hz.1])]
        rw [abs_of_nonneg (by linarith)] at hyx
        linarith [hz.2])
      rwa [abs_of_nonneg (sub_nonneg.2 hxy)]
    · have := est y x hy hx hyx' (fun z hz => by
        rw [abs_of_nonpos (by linarith [hz.2])]
        rw [abs_of_nonpos (by linarith)] at hyx
        linarith [hz.1])
      rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.2 hyx')]
      exact this
  rw [hDu] at hD
  simp only [D] at hD
  linarith

/-- `steps-rise`. -/
theorem steps_rise (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) (hn : 1 ≤ n) (w : ℝ) (hw : w = (b - a) / n)
    (x : ℕ → ℝ) (hx : ∀ i, x i = a + i * w) :
    ∑ i ∈ Finset.Icc 1 n, w * f (x i) - ∑ i ∈ Finset.Icc 1 n, w * f (x (i - 1))
      = (b - a) * (f b - f a) / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have tel : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, w * f (x i) - ∑ i ∈ Finset.Icc 1 m, w * f (x (i - 1))
      = w * (f (x m) - f (x 0)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Nat.add_sub_cancel]
      linear_combination ih
  have h0 : x 0 = a := by simp [hx]
  have h1 : x n = b := by
    rw [hx, hw]; field_simp; ring
  rw [tel n, h0, h1, hw]
  ring

/-- `inverse-area`. -/
theorem inverse_area (c : ℝ) (hc : 0 < c) (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 c))
    (hmono : StrictMonoOn f (Icc 0 c)) (hf0 : f 0 = 0)
    (hg : ∀ y ∈ Icc 0 (f c), g y ∈ Icc 0 c ∧ f (g y) = y)
    (hgf : ∀ x ∈ Icc 0 c, g (f x) = x) :
    (∫ x in (0 : ℝ)..c, f x) + (∫ y in (0 : ℝ)..(f c), g y) = c * f c := by
  have h0m : (0 : ℝ) ∈ Icc 0 c := left_mem_Icc.2 hc.le
  have hcm : c ∈ Icc 0 c := right_mem_Icc.2 hc.le
  have hrange : ∀ x ∈ Icc 0 c, f x ∈ Icc 0 (f c) := by
    intro x hx
    exact ⟨hf0 ▸ hmono.monotoneOn h0m hx hx.1, hmono.monotoneOn hx hcm hx.2⟩
  have hfc : 0 ≤ f c := (hrange c hcm).1
  have hgm : MonotoneOn g (Icc 0 (f c)) := by
    intro y hy z hz hyz
    have h1 := hg y hy
    have h2 := hg z hz
    rw [← hmono.le_iff_le h1.1 h2.1, h1.2, h2.2]
    exact hyz
  have hfi : ∀ s t, s ∈ Icc 0 c → t ∈ Icc 0 c → IntervalIntegrable f volume s t :=
    fun s t hs ht => (hf.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hgi : ∀ s t, s ∈ Icc 0 (f c) → t ∈ Icc 0 (f c) → IntervalIntegrable g volume s t :=
    fun s t hs ht => (hgm.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  let H : ℝ → ℝ := fun t => (∫ x in (0 : ℝ)..t, f x) + (∫ y in (0 : ℝ)..(f t), g y) - t * f t
  have est : ∀ s t, s ∈ Icc 0 c → t ∈ Icc 0 c → s ≤ t → |H t - H s| ≤ (t - s) * (f t - f s) := by
    intro s t hs ht hst
    have hfst : f s ≤ f t := hmono.monotoneOn hs ht hst
    have hsub : Icc s t ⊆ Icc 0 c := Icc_subset_Icc hs.1 ht.2
    have hsub' : Icc (f s) (f t) ⊆ Icc 0 (f c) :=
      Icc_subset_Icc (hrange s hs).1 (hrange t ht).2
    have a1 : f s * (t - s) ≤ ∫ x in s..t, f x := by
      have := integral_mono_on hst intervalIntegrable_const (hfi s t hs ht)
        (fun z hz => hmono.monotoneOn hs (hsub hz) hz.1)
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    have a2 : ∫ x in s..t, f x ≤ f t * (t - s) := by
      have := integral_mono_on hst (hfi s t hs ht) intervalIntegrable_const
        (fun z hz => hmono.monotoneOn (hsub hz) ht hz.2)
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] at this
    have hi := hgi _ _ (hrange s hs) (hrange t ht)
    have b1 : s * (f t - f s) ≤ ∫ y in (f s)..(f t), g y := by
      have := integral_mono_on hfst intervalIntegrable_const hi (fun z hz => by
        have := hgm (hrange s hs) (hsub' hz) hz.1
        rwa [hgf s hs] at this)
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    have b2 : ∫ y in (f s)..(f t), g y ≤ t * (f t - f s) := by
      have := integral_mono_on hfst hi intervalIntegrable_const (fun z hz => by
        have := hgm (hsub' hz) (hrange t ht) hz.2
        rwa [hgf t ht] at this)
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (f t - f s)] at this
    have c1 := integral_add_adjacent_intervals (hfi 0 s h0m hs) (hfi s t hs ht)
    have c2 := integral_add_adjacent_intervals
      (hgi 0 (f s) ⟨le_rfl, hfc⟩ (hrange s hs)) hi
    have e : H t - H s = (∫ x in s..t, f x) + (∫ y in (f s)..(f t), g y)
        - (t * f t - s * f s) := by
      simp only [H]; linarith
    rw [e, abs_le]
    constructor <;> nlinarith
  have hH : H c = H 0 := by
    refine const_of_small_increments H 0 c hc.le (fun x hx ε hε => ?_)
    obtain ⟨δ, hδ, K⟩ := Metric.continuousOn_iff.1 hf x hx ε hε
    refine ⟨δ, hδ, fun y hy hyx => ?_⟩
    have hfy := (K y hy (by rwa [Real.dist_eq])).le
    rw [Real.dist_eq] at hfy
    rcases le_total x y with hxy | hyx'
    · have := est x y hx hy hxy
      rw [abs_of_nonneg (sub_nonneg.2 hxy)]
      refine this.trans ?_
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hfy) (sub_nonneg.2 hxy)
    · have := est y x hy hx hyx'
      rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.2 hyx')]
      refine this.trans ?_
      rw [mul_comm ε]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hyx')
      rw [abs_sub_comm] at hfy
      exact (le_abs_self _).trans hfy
  have hH0 : H 0 = 0 := by simp [H, hf0]
  rw [hH0] at hH
  simp only [H] at hH
  linarith

/-- `three-cuts`. -/
theorem three_cuts (h : ℝ) (_hh : 0 < h) (A : Polynomial ℝ) (hA : A.degree ≤ 3) :
    ∫ z in (0 : ℝ)..h, A.eval z
      = h / 6 * (A.eval 0 + 4 * A.eval (h / 2) + A.eval h) := by
  have hn : A.natDegree < 4 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_degree_le.2 hA)
  have e : ∀ z : ℝ, A.eval z = A.coeff 0 + A.coeff 1 * z ^ 1 + A.coeff 2 * z ^ 2
      + A.coeff 3 * z ^ 3 := by
    intro z
    rw [Polynomial.eval_eq_sum_range' hn]
    simp [Finset.sum_range_succ]
  simp only [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      integral_pow, smul_eq_mul]
    push_cast
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `three-cuts-fourth`. -/
theorem three_cuts_fourth (c k R : ℝ) (_hc : 0 < c) (_hk : 0 < k) (_hR : c * k ^ 2 < R)
    (A : ℝ → ℝ) (hA : ∀ z, A z = π * (R - c * z ^ 2) ^ 2) :
    2 * k / 6 * (A (-k) + 4 * A 0 + A k) - ∫ z in (-k)..k, A z
      = 4 / 15 * π * c ^ 2 * k ^ 5 := by
  have e : A = fun z => π * R ^ 2 - 2 * π * R * c * z ^ 2 + π * c ^ 2 * z ^ 4 := by
    funext z; rw [hA]; ring
  subst e
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      integral_pow, smul_eq_mul]
    push_cast
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end Arche.Lessons.Claims.Integral1
