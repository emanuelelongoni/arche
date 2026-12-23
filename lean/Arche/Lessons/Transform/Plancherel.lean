import Mathlib

open MeasureTheory Filter Real
open scoped FourierTransform SchwartzMap Real Topology ComplexConjugate

namespace Arche.Lessons.Transform.Plancherel

open FourierTransform ContinuousLinearMap
noncomputable section
abbrev S := 𝓢(ℝ, ℂ)
abbrev Space (p : ENNReal) := Lp ℂ p (volume : Measure ℝ)

/-- ana.transform.plancherel.proof (a). Move the transform across conjugation, then invert. -/
theorem parseval (f g : S) :
    (∫ x, f x * conj (g x)) = ∫ x, 𝓕 f x * conj (𝓕 g x) := by
  let h : ℝ → ℂ := fun x => conj (𝓕 g x)
  have ih : Integrable h := Complex.conjCLE.toContinuousLinearMap.integrable_comp (𝓕 g).integrable
  have inv (x : ℝ) : 𝓕 h x = conj (g x) := by
    have e : 𝓕 h x = conj (𝓕⁻ (𝓕 ⇑g) x) := by
      rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul,
        fourier_real_eq_integral_exp_smul, ← integral_conj]
      apply integral_congr_ae
      filter_upwards with y
      simp only [h, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
      rfl
    rw [e, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  have move : (∫ x, 𝓕 f x * h x) = ∫ x, f x * 𝓕 h x := by
    change (∫ x, 𝓕 ⇑f x • h x) = ∫ x, f x • 𝓕 h x
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner f.integrable ih)
  simp_rw [inv] at move
  exact move.symm

def cut (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨n+1, n+2, by positivity, by linarith⟩

def localize {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderTriple 2 q]
    (n : ℕ) : Space 2 →L[ℝ] Space q :=
  holderL volume p 2 q (lsmul ℝ ℝ) (((cut n).continuous.memLp_of_hasCompactSupport
    (cut n).hasCompactSupport).toLp _)

lemma localize_ae {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderTriple 2 q]
    (n : ℕ) (u : Space 2) :
    ⇑(localize (p := p) (q := q) n u) =ᵐ[volume] fun x => cut n x • u x := by
  have h : MemLp (cut n) p volume :=
    (cut n).continuous.memLp_of_hasCompactSupport (cut n).hasCompactSupport
  refine ((lsmul ℝ ℝ (E := ℂ)).coeFn_holder (r := q) (h.toLp _) u).trans ?_
  filter_upwards [h.coeFn_toLp] with x hx
  simp only [lsmul_apply, hx]

lemma recover {p q : ENNReal} [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] [p.HolderTriple 2 q]
    (hq' : q ≠ ⊤) {f : ℝ → ℂ} (h : MemLp f q volume) (h₂ : MemLp f 2 volume) :
    Tendsto (fun n => localize (p := p) (q := q) n (h₂.toLp f)) atTop (𝓝 (h.toLp f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, gc, ge, _, _⟩ := h.exists_hasCompactSupport_eLpNorm_sub_le hq'
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨R, hR⟩ := gc.isCompact.isBounded.subset_closedBall 0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  rw [Lp.dist_def]
  have small : eLpNorm (⇑(localize (p := p) (q := q) n (h₂.toLp f)) - ⇑(h.toLp f)) q volume ≤
      ENNReal.ofReal (ε/2) := by
    refine le_trans (eLpNorm_mono_ae (Lp.aestronglyMeasurable _ |>.sub (Lp.aestronglyMeasurable _)) ?_) ge
    filter_upwards [localize_ae (p := p) (q := q) n (h₂.toLp f), h₂.coeFn_toLp,
      h.coeFn_toLp] with x hx h2 h1
    simp only [Pi.sub_apply, hx, h2, h1]
    by_cases hmem : x ∈ tsupport g
    · have eq := (cut n).one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall (show R ≤ (cut n).rIn by
          change R ≤ (n : ℝ) + 1; linarith) (hR hmem))
      simp [eq]
    · rw [image_eq_zero_of_notMem_tsupport hmem, sub_zero, show cut n x • f x - f x = (cut n x - 1) • f x by rw [sub_smul, one_smul], norm_smul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(cut n).nonneg (x := x), (cut n).le_one (x := x)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top small).trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; exact half_lt_self hε)

open scoped Convolution Pointwise

-- On a fixed compact interval, the same smooth mean approximates in both norms.
lemma smoothMean {g : ℝ → ℂ} (cg : Continuous g) (gc : HasCompactSupport g)
    {ε : ℝ} (he : 0 < ε) : ∃ b : S, eLpNorm (g - ⇑b) 2 volume ≤ ENNReal.ofReal ε := by
  let K := tsupport g + Metric.closedBall (0 : ℝ) 1
  have hc : IsCompact K := gc.isCompact.add (isCompact_closedBall _ _)
  let C := volume K ^ (1 / (2 : ENNReal).toReal)
  have fin : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hc.measure_lt_top.ne
  have small : Tendsto (fun r : ℝ => ENNReal.ofReal r * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
      (Or.inr fin)
  obtain ⟨r, hr, hsmall⟩ := (eventually_mem_nhdsWithin.and
    (small.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)))).exists
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuous_iff.mp
    (gc.uniformContinuous_of_continuous cg) r hr
  let t := min δ 1
  have ht : 0 < t := lt_min hd zero_lt_one
  let φ : ContDiffBump (0 : ℝ) := ⟨t/2, t, half_pos ht, half_lt_self ht⟩
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ
  let b : S := ((φ.hasCompactSupport_normed (μ := volume)).convolution (μ := volume) L gc
    ).toSchwartzMap ((φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      L φ.contDiff_normed cg.locallyIntegrable)
  have bound (x : ℝ) : dist (g x) (b x) ≤ r := by
    rw [dist_comm]
    exact φ.dist_normed_convolution_le cg.aestronglyMeasurable
      (fun y hy => (hu (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left δ 1))).le)
  have left : Function.support g ⊆ K := by
    intro x hx
    exact ⟨x, subset_tsupport g hx, 0, Metric.mem_closedBall_self zero_le_one, add_zero _⟩
  have right : Function.support ⇑b ⊆ K := by
    refine (support_convolution_subset_swap (μ := volume) (f := φ.normed volume)
      (g := g) L).trans (Set.add_subset_add (subset_tsupport g) ?_)
    rw [φ.support_normed_eq]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (min_le_right δ 1))
  exact ⟨b, (eLpNorm_sub_le_of_dist_bdd volume ENNReal.ofNat_ne_top
    hc.measurableSet.nullMeasurableSet (le_of_lt hr) (cg.sub b.continuous).aestronglyMeasurable
    bound left right).trans hsmall.le⟩

lemma denseSmooth : DenseRange (SchwartzMap.toLpCLM ℝ (E := ℝ) ℂ 2 volume) := by
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hr := half_pos (half_pos he)
  obtain ⟨g, gc, hg, cg, _⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr hr).ne'
  obtain ⟨b, hb⟩ := smoothMean cg gc hr
  refine ⟨_, ⟨b, rfl⟩, ?_⟩
  rw [Lp.dist_def]
  have eq : ⇑u - ⇑(b.toLp 2 volume) =ᵐ[volume] ⇑u - ⇑b :=
    EventuallyEq.rfl.sub (b.coeFn_toLp (p := 2) (by norm_num) volume)
  rw [SchwartzMap.toLpCLM_apply, eLpNorm_congr_ae eq]
  rw [← sub_add_sub_cancel ⇑u g ⇑b]
  have le := (eLpNorm_add_le (f := ⇑u - g) (g := g - ⇑b) (μ := volume)
    (by norm_num : (1 : ENNReal) ≤ 2)).trans (add_le_add hg hb)
  refine (ENNReal.toReal_mono (by finiteness) le).trans_lt ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal hr.le]
  linarith

lemma joint {f : ℝ → ℂ} (h₁ : MemLp f 1 volume) (h₂ : MemLp f 2 volume) :
    ∃ g : ℕ → S, Tendsto (fun n => (g n).toLp 1 volume) atTop (𝓝 (h₁.toLp f)) ∧
      Tendsto (fun n => (g n).toLp 2 volume) atTop (𝓝 (h₂.toLp f)) := by
  let J (g : S) := (g.toLp 1 volume, g.toLp 2 volume)
  let A (n : ℕ) (u : Space 2) := (localize (p := 2) (q := 1) n u,
    localize (p := ⊤) (q := 2) n u)
  have dense := denseSmooth
  have fixed (n : ℕ) : A n (h₂.toLp f) ∈ closure (Set.range J) := by
    apply dense.induction_on (p := fun u => A n u ∈ closure (Set.range J))
    · exact isClosed_closure.preimage (show Continuous (A n) by unfold A; fun_prop)
    intro g
    let b : S := ((cut n).hasCompactSupport.smul_right).toSchwartzMap
      ((cut n).contDiff.smul (g.smooth ⊤))
    apply subset_closure
    refine ⟨b, Prod.ext ?_ ?_⟩
    · apply Lp.ext
      filter_upwards [b.coeFn_toLp (p := 1) one_ne_zero volume, localize_ae (p := 2) (q := 1) n (g.toLp 2 volume),
        g.coeFn_toLp (p := 2) (by norm_num) volume] with x hx hy hz
      change b.toLp 1 volume x = localize (p := 2) (q := 1) n (g.toLp 2 volume) x
      rw [hx, hy, hz]; rfl
    · apply Lp.ext
      filter_upwards [b.coeFn_toLp (p := 2) (by norm_num) volume, localize_ae (p := ⊤) (q := 2) n (g.toLp 2 volume),
        g.coeFn_toLp (p := 2) (by norm_num) volume] with x hx hy hz
      change b.toLp 2 volume x = localize (p := ⊤) (q := 2) n (g.toLp 2 volume) x
      rw [hx, hy, hz]; rfl
  have both := (recover (p := 2) ENNReal.one_ne_top h₁ h₂).prodMk_nhds
    (recover (p := ⊤) ENNReal.ofNat_ne_top h₂ h₂)
  obtain ⟨v, hv, lim⟩ := mem_closure_iff_seq_limit.mp
    (isClosed_closure.mem_of_tendsto both (Eventually.of_forall fixed))
  choose g hg using hv
  rw [← funext hg] at lim
  exact ⟨g, lim.fst_nhds, lim.snd_nhds⟩

/-- ana.transform.plancherel.proof (b). Unique extension, isometry, surjectivity
and agreement with the integral on the intersection. -/
theorem extension :
    ∃ F : Space 2 →L[ℂ] Space 2,
      (∀ g : S, F (g.toLp 2 volume) = (𝓕 g).toLp 2 volume) ∧
      (∀ H : Space 2 →L[ℂ] Space 2, (∀ g : S, H (g.toLp 2 volume) =
        (𝓕 g).toLp 2 volume) → H = F) ∧
      Function.Bijective F ∧ (∀ u, ‖F u‖ = ‖u‖) ∧
      ∀ (f : ℝ → ℂ) (_ : Integrable f) (h : MemLp f 2 volume),
        ⇑(F (h.toLp f)) =ᵐ[volume] 𝓕 f := by
  let J := SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume
  have dense : DenseRange J := denseSmooth
  have norm (g : S) : ‖J (𝓕 g)‖ = ‖J g‖ := by
    change ‖(𝓕 g).toLp 2 volume‖ = ‖g.toLp 2 volume‖
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), SchwartzMap.inner_toL2_toL2_eq,
      RCLike.inner_apply]
    rw [parseval g g]
  let U := (fourierEquiv ℂ S).extendOfIsometry J.toLinearMap J.toLinearMap
    dense dense norm
  let F : Space 2 →L[ℂ] Space 2 := U.toContinuousLinearEquiv.toContinuousLinearMap
  have agrees (g : S) : F (g.toLp 2 volume) = (𝓕 g).toLp 2 volume := by
    apply LinearMap.extendOfNorm_eq
    · exact dense
    exact ⟨1, fun t => by rw [one_mul]; exact (norm t).le⟩
  refine ⟨F, agrees, ?_, U.bijective, U.norm_map, ?_⟩
  · intro H h
    exact DFunLike.coe_injective (dense.equalizer H.continuous F.continuous
      (funext fun g => (h g).trans (agrees g).symm))
  intro f hi h
  have h₁ := memLp_one_iff_integrable.mpr hi
  obtain ⟨g, h1, h2⟩ := joint h₁ h
  have uniform := ((Real.Lp.fourierTransformCLM ℝ ℂ).continuous.tendsto _).comp h1
  have pt (x : ℝ) : Tendsto (fun n => 𝓕 (g n) x) atTop (𝓝 (𝓕 f x)) := by
    have e := (show Continuous (fun v : BoundedContinuousFunction ℝ ℂ => v x) by
      fun_prop).tendsto _ |>.comp uniform
    simpa only [Function.comp_def, Real.Lp.fourierTransformCLM_apply, SchwartzMap.toLp, dite_eq_right one_ne_zero,
      fourierTransform_toLp] using! e
  have sq := (F.continuous.tendsto _).comp h2
  simp only [Function.comp_def, agrees] at sq
  obtain ⟨k, hk, lim⟩ := (tendstoInMeasure_of_tendsto_Lp sq).exists_seq_tendsto_ae
  filter_upwards [lim, ae_all_iff.mpr (fun n => (𝓕 (g (k n))).coeFn_toLp (p := 2) (by norm_num) volume)] with x hx ex
  exact tendsto_nhds_unique hx (((pt x).comp hk.tendsto_atTop).congr
    fun n => (ex n).symm)

/-- ana.transform.plancherel.proof. The integral identity and the full extension statement. -/
theorem plancherel :
    (∀ (f g : S),
      (∫ x, f x * conj (g x)) = ∫ x, 𝓕 f x * conj (𝓕 g x)) ∧
    (∃ F : Space 2 →L[ℂ] Space 2,
        (∀ g : S, F (g.toLp 2 volume) = (𝓕 g).toLp 2 volume) ∧
        (∀ H : Space 2 →L[ℂ] Space 2, (∀ g : S, H (g.toLp 2 volume) =
          (𝓕 g).toLp 2 volume) → H = F) ∧
        Function.Bijective F ∧ (∀ u, ‖F u‖ = ‖u‖) ∧
        ∀ (f : ℝ → ℂ) (_ : Integrable f) (h : MemLp f 2 volume),
          ⇑(F (h.toLp f)) =ᵐ[volume] 𝓕 f) :=
  ⟨parseval, extension⟩

end
end Arche.Lessons.Transform.Plancherel
