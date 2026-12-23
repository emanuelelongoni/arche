import Mathlib
open Set Filter MeasureTheory intervalIntegral
open scoped Topology InnerProductSpace
noncomputable section
namespace Arche.Lessons.Variations.DirectSpace

/-! The curves with a square integrable velocity, for the certificate of
ana.variations.direct.proof: weak convergence of the velocities gives uniform convergence of the
places. -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : ℝ} {p q : E}

/-- The velocities. -/
abbrev L2 (a b : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (volume.restrict (Ioc a b) : Measure ℝ)

/-- The curve with the start `p` and the velocity `v`. -/
def path (a : ℝ) (p : E) (v : ℝ → E) (t : ℝ) := p + ∫ s in a..t, v s

/-- The curves from `p` to `q` that are integrals of square integrable functions. -/
def H (a b : ℝ) (p q : E) : Set (ℝ → E) :=
  {x | ∃ v, MemLp v 2 (volume.restrict (Ioc a b)) ∧ (∀ t ∈ Icc a b, x t = path a p v t) ∧ x b = q}

/-- The functional. -/
def J (a b : ℝ) (V : ℝ → E → ℝ) (x : ℝ → E) := ∫ t in a..b, (1 / 2 * ‖deriv x t‖ ^ 2 + V t (x t))

/-- The functional in terms of the velocity. -/
def I (V : ℝ → E → ℝ) (p : E) (f : L2 a b E) := 1 / 2 * ‖f‖ ^ 2 + ∫ t in a..b, V t (path a p f t)

omit [InnerProductSpace ℝ E] in
lemma integrable (ab : a ≤ b) (f : L2 a b E) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr ((Lp.memLp f).integrable one_le_two)

omit [InnerProductSpace ℝ E] in
lemma integrableOn (f : L2 a b E) {s t : ℝ} (hs : a ≤ s) (st : s ≤ t) (ht : t ≤ b) :
    IntervalIntegrable f volume s t :=
  (integrable (hs.trans (st.trans ht)) f).mono_set (by
    rw [uIcc_of_le st, uIcc_of_le (hs.trans (st.trans ht))]; exact Icc_subset_Icc hs ht)

lemma continuousPath (ab : a ≤ b) (f : L2 a b E) : ContinuousOn (path a p f) (Icc a b) := by
  have c := continuousOn_primitive_interval' (integrable ab f) left_mem_uIcc
  rw [uIcc_of_le ab] at c
  exact continuousOn_const.add c

variable [CompleteSpace E]

/-- The scalar product with the indicator function of an interval. -/
lemma pairing (f : L2 a b E) {s t : ℝ} (hs : a ≤ s) (st : s ≤ t) (ht : t ≤ b) (e : E) :
    ⟪indicatorConstLp 2 (measurableSet_Ioc : MeasurableSet (Ioc s t)) (measure_ne_top _ _) e, f⟫_ℝ
      = ⟪e, ∫ x in s..t, f x⟫_ℝ := by
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hs ht), integral_of_le st]

/-- |x(t) - x(s)| ≤ √(t-s) ‖x'‖. -/
lemma modulus (f : L2 a b E) {s t : ℝ} (hs : a ≤ s) (st : s ≤ t) (ht : t ≤ b) :
    ‖∫ x in s..t, f x‖ ≤ √(t - s) * ‖f‖ := by
  let w := ∫ x in s..t, f x
  have h := real_inner_le_norm (indicatorConstLp 2 (measurableSet_Ioc : MeasurableSet (Ioc s t))
    (measure_ne_top (volume.restrict (Ioc a b)) _) w) f
  have m : (volume.restrict (Ioc a b)).real (Ioc s t) = t - s := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc hs ht), Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  rw [pairing f hs st ht, real_inner_self_eq_norm_sq, norm_indicatorConstLp two_ne_zero
    ENNReal.ofNat_ne_top, m, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at h
  rcases (norm_nonneg w).eq_or_lt with z | z
  · change ‖w‖ ≤ _
    rw [← z]
    positivity
  · exact le_of_mul_le_mul_left (by linarith [h, sq ‖w‖, mul_assoc ‖w‖ √(t - s) ‖f‖]) z

lemma pathDist (f : L2 a b E) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (path a p f s) (path a p f t) ≤ √(dist s t) * ‖f‖ := by
  wlog st : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this ht hs (le_of_not_ge st)
  rw [dist_comm, dist_eq_norm, path, path, add_sub_add_left_eq_sub,
    integral_interval_sub_left (integrableOn f le_rfl ht.1 ht.2) (integrableOn f le_rfl hs.1 hs.2),
    Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr st)]
  exact modulus f hs.1 st ht.2

/-- Step 1: the scalar products with the indicator functions give convergence at each time, and
the common modulus of continuity makes it uniform. -/
theorem uniform [FiniteDimensional ℝ E] {u : ℕ → L2 a b E} {v : L2 a b E} {c : ℝ}
    (bd : ∀ n, ‖u n‖ ≤ c) (weak : ∀ y, Tendsto (fun n => ⟪y, u n⟫_ℝ) atTop (𝓝 ⟪y, v⟫_ℝ)) :
    TendstoUniformlyOn (fun n => path a p (u n)) (path a p v) atTop (Icc a b) := by
  have pointwise (t) (ht : t ∈ Icc a b) :
      Tendsto (fun n => path a p (u n) t) atTop (𝓝 (path a p v t)) := by
    refine tendsto_const_nhds.add ?_
    let B := stdOrthonormalBasis ℝ E
    have e (f : L2 a b E) : ∑ i, ⟪indicatorConstLp 2 (measurableSet_Ioc : MeasurableSet (Ioc a t))
        (measure_ne_top _ _) (B i), f⟫_ℝ • B i = ∫ s in a..t, f s := by
      simp_rw [pairing f le_rfl ht.1 ht.2]
      exact B.sum_repr' _
    rw [← e v]
    exact (tendsto_finsetSum _ fun i _ => (weak _).smul_const _).congr fun n => e (u n)
  let F := fun n (t : Icc a b) => path a p (u n) t
  have eq : Equicontinuous F := by
    refine (Metric.uniformEquicontinuous_of_continuity_modulus (fun d => √d * c) ?_ F ?_).equicontinuous
    · have : Continuous fun d : ℝ => √d * c := by fun_prop
      simpa using this.tendsto 0
    · exact fun s t n => (pathDist (u n) s.2 t.2).trans
        (mul_le_mul_of_nonneg_left (bd n) (Real.sqrt_nonneg _))
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have h := (eq.tendsto_uniformFun_iff_pi atTop (fun t : Icc a b => path a p v t)).mpr
    (tendsto_pi_nhds.mpr fun t => pointwise t t.2)
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact UniformFun.tendsto_iff_tendstoUniformly.mp h

/-! ### The functional depends only on the velocity -/

omit [CompleteSpace E] in
lemma normSq (ab : a ≤ b) (f : L2 a b E) : ∫ t in a..b, ‖f t‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_of_le ab]
  simp_rw [real_inner_self_eq_norm_sq]

lemma velocity (ab : a ≤ b) (f : L2 a b E) {x : ℝ → E} (hx : ∀ t ∈ Icc a b, x t = path a p f t) :
    ∀ᵐ t, t ∈ Ioc a b → deriv x t = f t := by
  filter_upwards [(integrable ab f).ae_hasDerivAt_integral, Measure.ae_ne volume b] with t h n ht
  have I : t ∈ Ioo a b := ⟨ht.1, ht.2.lt_of_ne n⟩
  have d := (h (by rw [uIcc_of_le ab]; exact Ioc_subset_Icc_self ht) a left_mem_uIcc).const_add p
  exact (d.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds I.1 I.2) hx)).deriv

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma continuousPotential {V : ℝ → E → ℝ}
    (cV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) {x : ℝ → E}
    (cx : ContinuousOn x (Icc a b)) : ContinuousOn (fun t => V t (x t)) (Icc a b) :=
  cV.comp (continuousOn_id.prodMk cx) fun _ ht => ⟨ht, trivial⟩

lemma functional (ab : a ≤ b) {V : ℝ → E → ℝ}
    (cV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) (f : L2 a b E) {x : ℝ → E}
    (hx : ∀ t ∈ Icc a b, x t = path a p f t) : J a b V x = I V p f := by
  have e : J a b V x = ∫ t in a..b, (1 / 2 * ‖f t‖ ^ 2 + V t (path a p f t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [velocity ab f hx] with t h ht
    rw [uIoc_of_le ab] at ht
    rw [h ht, hx t (Ioc_subset_Icc_self ht)]
  have i : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
      ((Lp.memLp f).integrable_norm_pow two_ne_zero)
  rw [e, intervalIntegral.integral_add (i.const_mul _)
    ((continuousPotential cV (continuousPath ab f)).intervalIntegrable_of_Icc ab),
    intervalIntegral.integral_const_mul, normSq ab]
  rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma samePath [NormedSpace ℝ E] (f : L2 a b E) {v : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioc a b)] v) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ s in a..t, f s = ∫ s in a..t, v s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h] with s hs h
  rw [uIoc_of_le ht.1] at h
  exact hs ⟨h.1, h.2.trans ht.2⟩

omit [CompleteSpace E] in
lemma lift {x : ℝ → E} (hx : x ∈ H a b p q) :
    ∃ f : L2 a b E, (∀ t ∈ Icc a b, x t = path a p f t) ∧ x b = q := by
  obtain ⟨v, hv, h, e⟩ := hx
  refine ⟨hv.toLp v, fun t ht => ?_, e⟩
  rw [h t ht, path, path, samePath (hv.toLp v) hv.coeFn_toLp ht]

omit [CompleteSpace E] in
lemma mem (f : L2 a b E) (h : path a p f b = q) : path a p f ∈ H a b p q :=
  ⟨f, Lp.memLp f, fun _ _ => rfl, h⟩

/-! ### Integration by parts for square integrable velocities -/

/-- Integration by parts for integrals of integrable functions. -/
lemma product {φ ψ : ℝ → ℝ} (iφ : IntervalIntegrable φ volume a b)
    (iψ : IntervalIntegrable ψ volume a b) :
    ∫ t in a..b, (φ t * (∫ s in a..t, ψ s) + (∫ s in a..t, φ s) * ψ t) =
      (∫ t in a..b, φ t) * ∫ t in a..b, ψ t := by
  have h := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub
    (iφ.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
    (iψ.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  rw [intervalIntegral.integral_same, zero_mul, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [iφ.ae_hasDerivAt_integral, iψ.ae_hasDerivAt_integral] with t h1 h2 ht
  have ht := uIoc_subset_uIcc ht
  rw [(h1 ht a left_mem_uIcc).deriv, (h2 ht a left_mem_uIcc).deriv]

lemma parts [FiniteDimensional ℝ E] (ab : a ≤ b) {g : ℝ → E} (cg : ContinuousOn g (Icc a b))
    (w : L2 a b E) (w0 : ∫ t in a..b, w t = 0) :
    (∫ t in a..b, ⟪g t, ∫ s in a..t, w s⟫_ℝ) + ∫ t in a..b, ⟪∫ s in a..t, g s, w t⟫_ℝ = 0 := by
  let B := stdOrthonormalBasis ℝ E
  have ig := cg.intervalIntegrable_of_Icc (μ := volume) ab
  have iw := integrable ab w
  have uI : uIcc a b = Icc a b := uIcc_of_le ab
  have cW : ContinuousOn (fun t => ∫ s in a..t, w s) (uIcc a b) :=
    continuousOn_primitive_interval' iw left_mem_uIcc
  have cG : ContinuousOn (fun t => ∫ s in a..t, g s) (uIcc a b) :=
    continuousOn_primitive_interval' ig left_mem_uIcc
  let φ := fun i t => ⟪B i, g t⟫_ℝ
  let ψ := fun i t => ⟪B i, w t⟫_ℝ
  have iφ (i) : IntervalIntegrable (φ i) volume a b :=
    (continuousOn_const.inner cg).intervalIntegrable_of_Icc ab
  have iψ (i) : IntervalIntegrable (ψ i) volume a b :=
    ⟨(innerSL ℝ (B i)).integrable_comp iw.1, (innerSL ℝ (B i)).integrable_comp iw.2⟩
  have pull {f : ℝ → E} (i) (hf : IntervalIntegrable f volume a b) (t) (ht : t ∈ uIcc a b) :
      ∫ s in a..t, ⟪B i, f s⟫_ℝ = ⟪B i, ∫ s in a..t, f s⟫_ℝ :=
    (innerSL ℝ (B i)).intervalIntegral_comp_comm
      (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc ht))
  have i1 : IntervalIntegrable (fun t => ⟪g t, ∫ s in a..t, w s⟫_ℝ) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.inner (by rwa [uI]) cW
  have term (i) : IntervalIntegrable
      (fun t => φ i t * (∫ s in a..t, ψ i s) + (∫ s in a..t, φ i s) * ψ i t) volume a b :=
    ((iφ i).mul_continuousOn (continuousOn_primitive_interval' (iψ i) left_mem_uIcc)).add
      ((iψ i).continuousOn_mul (continuousOn_primitive_interval' (iφ i) left_mem_uIcc))
  have split (t) (ht : t ∈ uIcc a b) :
      ∑ i, (φ i t * (∫ s in a..t, ψ i s) + (∫ s in a..t, φ i s) * ψ i t) =
        ⟪g t, ∫ s in a..t, w s⟫_ℝ + ⟪∫ s in a..t, g s, w t⟫_ℝ := by
    rw [Finset.sum_add_distrib, ← B.sum_inner_mul_inner (g t), ← B.sum_inner_mul_inner _ (w t)]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [pull i iw t ht, real_inner_comm (B i) (g t)]
    · rw [pull i ig t ht, real_inner_comm (B i) (∫ s in a..t, g s)]
  have isum : IntervalIntegrable (fun t => ∑ i,
      (φ i t * (∫ s in a..t, ψ i s) + (∫ s in a..t, φ i s) * ψ i t)) volume a b :=
    (IntervalIntegrable.sum Finset.univ fun i _ => term i).congr fun t _ => Finset.sum_apply _ _ _
  have i12 : IntervalIntegrable (fun t => ⟪g t, ∫ s in a..t, w s⟫_ℝ + ⟪∫ s in a..t, g s, w t⟫_ℝ)
      volume a b := isum.congr fun t ht => split t (uIoc_subset_uIcc ht)
  have i2 : IntervalIntegrable (fun t => ⟪∫ s in a..t, g s, w t⟫_ℝ) volume a b := by
    simpa using! i12.sub i1
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_congr split,
    intervalIntegral.integral_finsetSum fun i _ => term i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [product (iφ i) (iψ i), pull i iw b right_mem_uIcc, w0, inner_zero_right, mul_zero]

end Arche.Lessons.Variations.DirectSpace
