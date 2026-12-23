import Arche.Lessons.SobolevSpaces.SobolevLines
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
Rellich's theorem: local means change all functions of the sequence by equally little, and for a
fixed radius they satisfy the conditions of Arzelà and Ascoli.
-/

namespace Arche.Lessons.SobolevSpaces.Rellich
open MeasureTheory Filter Topology Set
open Arche.Lessons.SobolevSpaces.Basic Arche.Lessons.SobolevSpaces.Weak
open scoped ENNReal NNReal ContDiff Gradient BoundedContinuousFunction

variable {n : ℕ} {U : Set (E n)} {p : ℝ≥0∞}

/-- Extended by `0`, the functions of `W^{1,p}_0(U)` belong to `W^{1,p}(ℝⁿ)`. -/
lemma extend [Fact (1 ≤ p)] (hU : IsOpen U) {f : E n → ℝ} {g : E n → E n}
    (h : HasGrad0 U p f g) : HasGrad univ p (U.indicator f) (U.indicator g) := by
  have mU := hU.measurableSet
  obtain ⟨φ, tφ, l⟩ := h.limit
  have ind {Y : Type} [NormedAddCommGroup Y] {u v : E n → Y} (hu : ∀ x, x ∉ U → u x = 0) :
      eLpNorm (u - U.indicator v) p (volume.restrict univ) = eLpNorm (u - v) p (volume.restrict U) := by
    rw [Measure.restrict_univ, ← eLpNorm_indicator_eq_eLpNorm_restrict mU.nullMeasurableSet]
    congr 1
    ext1 x
    by_cases hx : x ∈ U <;> simp [hx, hu]
  refine HasGrad.of_limit (fun j => (tφ j).hasGrad) ?_ ?_ (f' := φ) (g' := fun j => ∇ (φ j)) ?_
  · rw [Measure.restrict_univ, memLp_indicator_iff_restrict mU.nullMeasurableSet]; exact h.fun_mem
  · rw [Measure.restrict_univ, memLp_indicator_iff_restrict mU.nullMeasurableSet]; exact h.grad_mem
  · refine sobTendsto_iff.mpr ⟨l.fst.congr fun j => (ind fun x hx => ?_).symm,
      l.snd.congr fun j => (ind fun x hx => ?_).symm⟩
    · exact image_eq_zero_of_notMem_tsupport fun k => hx ((tφ j).supp k)
    · have : fderiv ℝ (φ j) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun k => hx ((tφ j).supp (tsupport_fderiv_subset ℝ k))
      simp [gradient, this]

/-- Step 1. The mean with the radius `ε` differs from `f` by at most `ε‖∇f‖_p`. -/
lemma mean_error [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (φ : ContDiffBump (0 : E n)) {f : E n → ℝ}
    {g : E n → E n} (h : HasGrad univ p f g) :
    eLpNorm (mean φ f - f) p volume ≤ ENNReal.ofReal φ.rOut * eLpNorm g p volume := by
  refine mean_sub_le hp' φ (by simpa using h.fun_mem) fun y hy => ?_
  have := difference hp' h (-y)
  simp only [← sub_eq_add_neg] at this
  refine this.trans (mul_le_mul_left ?_ _)
  rw [eNorm_neg, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hy.le

/-- For a fixed radius the means are bounded and Lipschitz continuous, with constants that depend
only on the integral of `|f|`. -/
lemma mean_bounds (φ : ContDiffBump (0 : E n)) : ∃ M C : ℝ≥0, ∀ f : E n → ℝ, Integrable f →
    ∀ B : ℝ, ∫ x, |f x| ≤ B → (∀ x, |mean φ f x| ≤ M * B) ∧
      ∀ x y, |mean φ f x - mean φ f y| ≤ C * B * dist x y := by
  let ρ := φ.normed volume
  have cρ : Continuous ρ := φ.continuous_normed
  have kρ : HasCompactSupport ρ := φ.hasCompactSupport_normed
  obtain ⟨M, hM⟩ := cρ.bounded_above_of_compact_support kρ
  obtain ⟨C, hC⟩ := (φ.contDiff_normed (n := 1)).lipschitzWith_of_hasCompactSupport kρ
    one_ne_zero
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨⟨M, M0⟩, C, fun f hf B hB => ?_⟩
  have e (x) : mean φ f x = ∫ z, ρ (x - z) * f z := by
    rw [← integral_sub_left_eq_self _ volume x]
    simp [mean, ρ]
  have int (x) : Integrable fun z => ρ (x - z) * f z :=
    hf.bdd_mul (c := M) (cρ.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun z => hM _)
  constructor
  · intro x
    rw [e, ← Real.norm_eq_abs]
    calc _ ≤ ∫ z, M * |f z| := by
          refine norm_integral_le_of_norm_le (hf.abs.const_mul M) (.of_forall fun z => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
      _ ≤ M * B := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hB M0
  · intro x y
    rw [e, e, ← integral_sub (int x) (int y), ← Real.norm_eq_abs]
    calc _ ≤ ∫ z, C * dist x y * |f z| := by
          refine norm_integral_le_of_norm_le (hf.abs.const_mul _) (.of_forall fun z => ?_)
          rw [← sub_mul, norm_mul, ← dist_eq_norm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          simpa using hC.dist_le_mul (x - z) (y - z)
      _ ≤ _ := by
          rw [integral_const_mul]
          have := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ C * dist x y)
          linarith

/-- The means of a function that is `0` outside of a ball are `0` outside of a larger ball. -/
lemma mean_zero (φ : ContDiffBump (0 : E n)) {f : E n → ℝ} {R : ℝ} (hf : ∀ x, R < ‖x‖ → f x = 0)
    {x : E n} (hx : R + φ.rOut < ‖x‖) : mean φ f x = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  by_cases hy : ‖y‖ < φ.rOut
  · have : R < ‖x - y‖ := by linarith [norm_sub_norm_le x y]
    simp [hf _ this]
  · have : y ∉ Function.support (φ.normed volume) := by
      rw [φ.support_normed_eq]; simpa using hy
    simp [Function.notMem_support.mp this]

/-- A sequence that converges in one norm and is a Cauchy sequence in another one converges to
the same limit in the other one. -/
lemma transfer {α : Type*} [MeasurableSpace α] {μ : Measure α} {q r : ℝ≥0∞} (hq : q ≠ 0)
    (hr : 1 ≤ r) {f : ℕ → α → ℝ} {g : α → ℝ} (mf : ∀ j, MemLp (f j) r μ)
    (l : Tendsto (fun j => eLpNorm (f j - g) q μ) atTop (𝓝 0))
    (c : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ j ≥ N, ∀ k ≥ N, eLpNorm (f j - f k) r μ < ε) :
    MemLp g r μ ∧ Tendsto (fun j => eLpNorm (f j - g) r μ) atTop (𝓝 0) := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  have cau : CauchySeq fun j => (mf j).toLp (f j) := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := c ε hε
    exact ⟨N, fun j hj k hk => by rw [Lp.edist_toLp_toLp]; exact hN j hj k hk⟩
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete cau
  have lF : Tendsto (fun j => eLpNorm (f j - (F : α → ℝ)) r μ) atTop (𝓝 0) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hF
    exact hF.congr fun j => eLpNorm_congr_ae ((mf j).coeFn_toLp.sub .rfl)
  have e : F =ᵐ[μ] g := by
    obtain ⟨a, ha, la⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hq l).exists_seq_tendsto_ae
    obtain ⟨b, hb, lb⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le hr).ne'
      (lF.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
    filter_upwards [la, lb] with x hx hy
    exact tendsto_nhds_unique hy (hx.comp hb.tendsto_atTop)
  exact ⟨(Lp.memLp F).ae_eq e, lF.congr fun j => eLpNorm_congr_ae (EventuallyEq.rfl.sub e)⟩

/-- The norm in `L^p(U)` of a function on the space that is `0` outside of `U`. -/
lemma norm_ind (hU : IsOpen U) {f f' : E n → ℝ} {q : ℝ≥0∞} :
    eLpNorm (U.indicator f - U.indicator f') q volume = eLpNorm (f - f') q (volume.restrict U) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet]
  congr 1
  ext1 x
  by_cases hx : x ∈ U <;> simp [hx]

/-- Step 2. A subsequence is a Cauchy sequence in `L^p(U)`. -/
lemma cauchy [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (hU : IsOpen U) (bU : Bornology.IsBounded U)
    {f : ℕ → E n → ℝ} {g : ℕ → E n → E n} (h : ∀ j, HasGrad0 U p (f j) (g j)) {K : ℝ≥0∞}
    (Kt : K ≠ ⊤) (hK : ∀ j, sobNorm U p (f j) (g j) ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ j ≥ N, ∀ k ≥ N,
      eLpNorm (f (σ j) - f (σ k)) p (volume.restrict U) < ε := by
  have p1 : 1 ≤ p := Fact.out
  have mU := hU.measurableSet
  have vU : volume U ≠ ⊤ := bU.measure_lt_top.ne
  let F (j : ℕ) := U.indicator (f j)
  have hF (j) : HasGrad univ p (F j) (U.indicator (g j)) := extend hU (h j)
  have gK (j) : eLpNorm (U.indicator (g j)) p volume ≤ K := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict mU.nullMeasurableSet]
    exact le_add_self.trans (hK j)
  -- the bound in `L¹`
  let B' : ℝ≥0∞ := K * volume U ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have q1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' p1
  have B't : B' ≠ ⊤ := ENNReal.mul_ne_top Kt (ENNReal.rpow_ne_top_of_nonneg (by
    simp only [ENNReal.toReal_one, div_one, sub_nonneg]
    exact (div_le_one (by linarith)).mpr q1) vU)
  have one (j) : eLpNorm (F j) 1 volume ≤ B' := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict mU.nullMeasurableSet]
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ p1 (h j).fun_mem.aestronglyMeasurable
    rw [Measure.restrict_apply_univ] at this
    exact this.trans (mul_le_mul_left (le_self_add.trans (hK j)) _)
  have int (j) : Integrable (F j) := by
    rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
    exact (one j).trans_lt (lt_top_iff_ne_top.mpr B't)
  have intB (j) : ∫ x, |F j x| ≤ B'.toReal := by
    have a := ENNReal.toReal_mono B't (one j)
    rwa [eLpNorm_one_eq_lintegral_eNorm (int j).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm (int j).aestronglyMeasurable] at a
  -- one compact set for all means with radius at most `1`
  obtain ⟨R, hR⟩ := bU.subset_closedBall 0
  have zero (j x) (hx : R < ‖x‖) : F j x = 0 :=
    indicator_of_notMem (fun k => by have := mem_closedBall_zero_iff.mp (hR k); linarith) _
  let L := Metric.closedBall (0 : E n) (R + 1)
  have cL : IsCompact L := isCompact_closedBall _ _
  have : CompactSpace L := isCompact_iff_compactSpace.mp cL
  have r0 (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  let φ (m : ℕ) : ContDiffBump (0 : E n) := bump n (1 / ((m : ℝ) + 1)) (r0 m)
  have r1 (m : ℕ) : (φ m).rOut ≤ 1 := by
    change 1 / ((m : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]
  have cm (m j) : Continuous (mean (φ m) (F j)) :=
    (mean_smooth (φ m) (int j).locallyIntegrable).continuous
  let w (m j : ℕ) : L →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => mean (φ m) (F j) x, by fun_prop⟩
  -- Arzelà and Ascoli for each radius
  have comp (m) : IsCompact (closure (range (w m))) := by
    obtain ⟨M, C, hMC⟩ := mean_bounds (φ m)
    have b (j) := hMC (F j) (int j) B'.toReal (intB j)
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (M * B'.toReal))
      (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ x ⟨j, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (b j).1 x
    · refine (LipschitzWith.uniformEquicontinuous _ (C * B'.toNNReal) ?_).equicontinuous
      rintro ⟨_, j, rfl⟩
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      exact (b j).2 x y
  -- the diagonal sequence: the product of these compact sets is compact
  obtain ⟨W, -, σ, hσ, lσ⟩ := (isCompact_univ_pi comp).tendsto_subseq
    (x := fun j m => w m j) fun j m _ => subset_closure ⟨j, rfl⟩
  have lm (m) : CauchySeq fun j => w m (σ j) := ((tendsto_pi_nhds.mp lσ) m).cauchySeq
  refine ⟨σ, hσ, fun ε hε => ?_⟩
  -- a radius that is small enough
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ENNReal.ofReal (1 / ((m : ℝ) + 1)) * K < ε / 3 := by
    have a := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at a
    have b := ENNReal.Tendsto.mul_const a (.inr Kt)
    rw [zero_mul] at b
    exact (b.eventually_lt_const (ENNReal.div_pos hε.ne' (by simp))).exists
  have err (j) : eLpNorm (mean (φ m) (F j) - F j) p volume < ε / 3 :=
    (mean_error hp' (φ m) (hF j)).trans_lt ((mul_le_mul_right (gK j) _).trans_lt hm)
  -- the means form a Cauchy sequence in `L^p`
  have pos : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  have vL : volume L ^ (p.toReal)⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) cL.measure_lt_top.ne
  obtain ⟨d, d0, hd⟩ : ∃ d : ℝ, 0 < d ∧ volume L ^ (p.toReal)⁻¹ * ENNReal.ofReal d < ε / 3 := by
    have t : Tendsto (fun c : ℝ => volume L ^ (p.toReal)⁻¹ * ENNReal.ofReal c) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := volume L ^ (p.toReal)⁻¹)
        (ENNReal.tendsto_ofReal (tendsto_id (α := ℝ) (x := 𝓝 0))) (.inr vL)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (t.eventually_lt_const pos)).exists
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (lm m) d d0
  have near {j k} (hj : N ≤ j) (hk : N ≤ k) :
      eLpNorm (mean (φ m) (F (σ j)) - mean (φ m) (F (σ k))) p volume < ε / 3 := by
    have sup : Function.support (mean (φ m) (F (σ j)) - mean (φ m) (F (σ k))) ⊆ L := by
      intro x hx
      by_contra hL
      have a : R + (φ m).rOut < ‖x‖ := by
        have : R + 1 < ‖x‖ := by simpa [L] using hL
        linarith [r1 m]
      exact hx (by simp [mean_zero _ (zero _) a])
    rw [← eLpNorm_restrict_eq_of_support_subset ((cm m _).sub (cm m _)).aestronglyMeasurable sup]
    refine (eLpNorm_le_of_ae_bound (C := d) ((cm m _).sub (cm m _)).aestronglyMeasurable ?_).trans_lt
      (by simpa using hd)
    filter_upwards [ae_restrict_mem cL.measurableSet] with x hx
    have := (BoundedContinuousFunction.dist_coe_le_dist (f := w m (σ j)) (g := w m (σ k)) ⟨x, hx⟩)
    rw [Real.dist_eq] at this
    exact this.trans (hN j hj k hk).le
  refine ⟨N, fun j hj k hk => ?_⟩
  rw [← norm_ind hU]
  have e : F (σ j) - F (σ k) = (F (σ j) - mean (φ m) (F (σ j))) +
      ((mean (φ m) (F (σ j)) - mean (φ m) (F (σ k))) + (mean (φ m) (F (σ k)) - F (σ k))) := by abel
  change eLpNorm (F (σ j) - F (σ k)) p volume < ε
  rw [e]
  calc _ ≤ _ := (eLpNorm_add_le p1).trans (add_le_add_right (eLpNorm_add_le p1) _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by
        rw [eLpNorm_sub_comm (F (σ j))]
        exact ENNReal.add_lt_add (err _) (ENNReal.add_lt_add (near hj hk) (err _))
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- Part (a). -/
theorem compact [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (hU : IsOpen U) (bU : Bornology.IsBounded U)
    {f : ℕ → E n → ℝ} {g : ℕ → E n → E n} (h : ∀ j, HasGrad0 U p (f j) (g j)) {K : ℝ≥0∞}
    (Kt : K ≠ ⊤) (hK : ∀ j, sobNorm U p (f j) (g j) ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, MemLp u p (volume.restrict U) ∧
      Tendsto (fun j => eLpNorm (f (σ j) - u) p (volume.restrict U)) atTop (𝓝 0) := by
  obtain ⟨σ, hσ, c⟩ := cauchy hp' hU bU h Kt hK
  have mf (j) := (h (σ j)).fun_mem
  have cau : CauchySeq fun j => (mf j).toLp (f (σ j)) := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := c ε hε
    exact ⟨N, fun j hj k hk => by rw [Lp.edist_toLp_toLp]; exact hN j hj k hk⟩
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨σ, hσ, F, Lp.memLp F, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hF
  exact hF.congr fun j => eLpNorm_congr_ae ((mf j).coeFn_toLp.sub .rfl)

/-- Hölder's inequality in the form `‖g‖_q ≤ ‖g‖_p^{1-θ} ‖g‖_r^θ`. -/
lemma interpolate {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) {a q r θ : ℝ} (ha : 0 < a) (hq : 0 < q) (hr : 0 < r)
    (t0 : 0 < θ) (t1 : θ < 1) (e : 1 / q = (1 - θ) / a + θ / r) :
    eLpNorm g (ENNReal.ofReal q) μ ≤
      eLpNorm g (ENNReal.ofReal a) μ ^ (1 - θ) * eLpNorm g (ENNReal.ofReal r) μ ^ θ := by
  have s0 : 0 < 1 - θ := by linarith
  have tri : ENNReal.HolderTriple (ENNReal.ofReal (a / (1 - θ))) (ENNReal.ofReal (r / θ))
      (ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [inv_div, inv_div, ← one_div, e]⟩
  have m (s : ℝ) : AEStronglyMeasurable (fun x => ‖g x‖ ^ s) μ :=
    (hg.norm.aemeasurable.pow_const s).aestronglyMeasurable
  have h := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (a / (1 - θ)))
    (q := ENNReal.ofReal (r / θ)) (r := ENNReal.ofReal q) (m (1 - θ)) (m θ)
  rw [eLpNorm_norm_rpow g hg s0, eLpNorm_norm_rpow g hg t0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ s0.ne', div_mul_cancel₀ _ t0.ne'] at h
  refine le_trans (le_of_eq ?_) h
  rw [← eLpNorm_norm g hg]
  congr 1
  ext x
  change ‖g x‖ = ‖g x‖ ^ (1 - θ) * ‖g x‖ ^ θ
  rw [← Real.rpow_add_of_nonneg (norm_nonneg _) s0.le t0.le, sub_add_cancel, Real.rpow_one]

/-- Step 3, part (b). One subsequence serves for all exponents below `p*`. -/
theorem higher {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) (hU : IsOpen U) (bU : Bornology.IsBounded U)
    {f : ℕ → E n → ℝ} {g : ℕ → E n → E n} (h : ∀ j, HasGrad0 U (ENNReal.ofReal p) (f j) (g j))
    {K : ℝ≥0∞} (Kt : K ≠ ⊤) (hK : ∀ j, sobNorm U (ENNReal.ofReal p) (f j) (g j) ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, ∀ q : ℝ, 1 ≤ q → q < n * p / (n - p) →
      MemLp u (ENNReal.ofReal q) (volume.restrict U) ∧
      Tendsto (fun j => eLpNorm (f (σ j) - u) (ENNReal.ofReal q) (volume.restrict U))
        atTop (𝓝 0) := by
  have p0 : 0 < p := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have d0 : (0 : ℝ) < n - p := by linarith
  have P1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal p1
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨P1⟩
  have P0 : ENNReal.ofReal p ≠ 0 := by simpa using p0
  obtain ⟨σ, hσ, u, mu, lu⟩ := compact (by simp) hU bU h Kt hK
  have mf (j) := (h (σ j)).fun_mem
  refine ⟨σ, hσ, u, fun q q1 hq => ?_⟩
  have q0 : 0 < q := by linarith
  have Q1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal q1
  have fin : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]; exact bU.measure_lt_top⟩
  rcases le_or_gt q p with qp | qp
  · -- a smaller exponent on a set of finite measure
    have QP := ENNReal.ofReal_le_ofReal qp
    refine ⟨mu.mono_exponent QP, ?_⟩
    let c := volume.restrict U univ ^ (1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal p).toReal)
    have ct : c ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
      rw [ENNReal.toReal_ofReal q0.le, ENNReal.toReal_ofReal p0.le, sub_nonneg]
      exact one_div_le_one_div_of_le q0 qp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun j => eLpNorm (f (σ j) - u) (ENNReal.ofReal p) (volume.restrict U) * c) ?_
      (fun _ => zero_le) fun j =>
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ QP ((mf j).sub mu).aestronglyMeasurable
    simpa using ENNReal.Tendsto.mul_const lu (.inr ct)
  · -- between `p` and `p*`
    set r : ℝ := n * p / (n - p) with hr
    have r0 : 0 < r := by positivity
    have S (j) := SobolevLines.sobolev p1 pn (extend hU (h j))
    let D := ENNReal.ofReal (SobolevLines.factor n p) * K
    have Dt : D ≠ ⊤ := ENNReal.mul_ne_top (by simp) Kt
    have hD (j) : eLpNorm (f j) (ENNReal.ofReal r) (volume.restrict U) ≤ D := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet]
      refine (S j).2.trans (mul_le_mul_right ?_ _)
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet]
      exact le_add_self.trans (hK j)
    have mr (j) : MemLp (f j) (ENNReal.ofReal r) (volume.restrict U) := by
      rw [← memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet]; exact (S j).1
    -- the exponent `θ`
    obtain ⟨θ, t0, t1, e⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 1 / q = (1 - θ) / p + θ / r := by
      have a : 1 / q < 1 / p := one_div_lt_one_div_of_lt p0 qp
      have b : 1 / r < 1 / q := one_div_lt_one_div_of_lt q0 hq
      refine ⟨(1 / p - 1 / q) / (1 / p - 1 / r), by apply div_pos <;> linarith,
        (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
      have c : 1 / p - 1 / r ≠ 0 := by linarith
      set A := 1 / p
      set B := 1 / r
      have : (1 - (A - 1 / q) / (A - B)) / p + (A - 1 / q) / (A - B) / r =
          (1 - (A - 1 / q) / (A - B)) * A + (A - 1 / q) / (A - B) * B := by
        simp only [A, B]; ring
      rw [this]; field_simp; ring
    have ip {v : E n → ℝ} (hv : AEStronglyMeasurable v (volume.restrict U)) :=
      interpolate hv p0 q0 r0 t0 t1 e
    have mq (j) : MemLp (f (σ j)) (ENNReal.ofReal q) (volume.restrict U) :=
      (mr _).mono_exponent (ENNReal.ofReal_le_ofReal hq.le)
    refine transfer P0 Q1 mq lu fun ε hε => ?_
    -- the first factor tends to `0`, and the second one is bounded
    have two (j k) : eLpNorm (f (σ j) - f (σ k)) (ENNReal.ofReal r) (volume.restrict U) ≤ D + D := by
      rw [sub_eq_add_neg]
      refine (eLpNorm_add_le ?_).trans (add_le_add (hD _) (by rw [eLpNorm_neg]; exact hD _))
      exact Q1.trans (ENNReal.ofReal_le_ofReal hq.le)
    have DD : (D + D) ^ θ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg t0.le (by finiteness)
    have lim : Tendsto (fun s : ℝ≥0∞ => (s + s) ^ (1 - θ) * (D + D) ^ θ) (𝓝 0) (𝓝 0) := by
      have a : Tendsto (fun s : ℝ≥0∞ => (s + s) ^ (1 - θ)) (𝓝 0) (𝓝 ((0 + 0) ^ (1 - θ))) :=
        (tendsto_id.add tendsto_id).ennrpow_const _
      rw [add_zero, ENNReal.zero_rpow_of_pos (by linarith)] at a
      simpa using ENNReal.Tendsto.mul_const a (.inr DD)
    have mono : ∀ᶠ s in 𝓝 (0 : ℝ≥0∞), (s + s) ^ (1 - θ) * (D + D) ^ θ < ε :=
      lim.eventually_lt_const hε
    obtain ⟨δ, δ0, hδ⟩ := (ENNReal.nhds_zero_basis_Iic.eventually_iff).mp mono
    obtain ⟨N', hN'⟩ := eventually_atTop.mp (lu.eventually_le_const δ0)
    refine ⟨N', fun j hj k hk => ?_⟩
    refine (ip ((mf j).sub (mf k)).aestronglyMeasurable).trans_lt (lt_of_le_of_lt ?_
      (hδ (mem_Iic.mpr le_rfl)))
    refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by linarith)) (ENNReal.rpow_le_rpow (two j k) t0.le)
    calc _ = eLpNorm ((f (σ j) - u) + (u - f (σ k))) (ENNReal.ofReal p) (volume.restrict U) := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := eLpNorm_add_le P1
      _ ≤ _ := by rw [eLpNorm_sub_comm u]; exact add_le_add (hN' j hj) (hN' k hk)

/-- ana.sobolev.rellich.proof. Let `U` be open and bounded, `1 ≤ p < ∞`, and `f_j ∈ W^{1,p}_0(U)`
with bounded norms. (a) A subsequence converges in `L^p(U)`. (b) If `p < n`, a subsequence
converges in `L^q(U)` for every `q` with `1 ≤ q < p*`. -/
theorem rellich {p : ℝ} (p1 : 1 ≤ p) (hU : IsOpen U) (bU : Bornology.IsBounded U)
    {f : ℕ → E n → ℝ} {g : ℕ → E n → E n} (h : ∀ j, HasGrad0 U (ENNReal.ofReal p) (f j) (g j))
    {K : ℝ≥0∞} (Kt : K ≠ ⊤) (hK : ∀ j, sobNorm U (ENNReal.ofReal p) (f j) (g j) ≤ K) :
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, MemLp u (ENNReal.ofReal p) (volume.restrict U) ∧
      Tendsto (fun j => eLpNorm (f (σ j) - u) (ENNReal.ofReal p) (volume.restrict U))
        atTop (𝓝 0)) ∧
    (p < n → ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, ∀ q : ℝ, 1 ≤ q → q < n * p / (n - p) →
      MemLp u (ENNReal.ofReal q) (volume.restrict U) ∧
      Tendsto (fun j => eLpNorm (f (σ j) - u) (ENNReal.ofReal q) (volume.restrict U))
        atTop (𝓝 0)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal p1⟩
  exact ⟨compact (by simp) hU bU h Kt hK, fun pn => higher p1 pn hU bU h Kt hK⟩

end Arche.Lessons.SobolevSpaces.Rellich
