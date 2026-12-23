import Mathlib
import Arche.Lessons.HilbertSpaces.Weak
import Arche.Lessons.Contractions.Gronwall
import Arche.Lessons.Variations.EulerLagrange
import Arche.Lessons.Variations.DirectSpace
open Set Filter MeasureTheory intervalIntegral
open scoped Topology InnerProductSpace
noncomputable section
namespace Arche.Lessons.Variations.Direct
open Arche.Lessons.Variations.DirectSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {a b : ℝ} {p q : E} {V : ℝ → E → ℝ}

/-! ### Steps 1 and 2 -/

/-- Uniform convergence of the places gives uniform convergence of V(t,x), since the values stay
in a compact set. -/
lemma potential [FiniteDimensional ℝ E]
    (cV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) {u : ℕ → L2 a b E} {v : L2 a b E}
    {c : ℝ} (bd : ∀ n, ‖u n‖ ≤ c)
    (h : TendstoUniformlyOn (fun n => path a p (u n)) (path a p v) atTop (Icc a b)) :
    TendstoUniformlyOn (fun n t => V t (path a p (u n) t)) (fun t => V t (path a p v t)) atTop
      (Icc a b) := by
  let R := √(b - a) * max c ‖v‖
  have ball (f : L2 a b E) (hf : ‖f‖ ≤ max c ‖v‖) (t) (ht : t ∈ Icc a b) :
      (t, path a p f t) ∈ Icc a b ×ˢ Metric.closedBall p R := by
    refine ⟨ht, mem_closedBall_iff_norm.mpr ?_⟩
    rw [path, add_sub_cancel_left]
    exact (modulus f le_rfl ht.1 ht.2).trans (mul_le_mul
      (Real.sqrt_le_sqrt (by linarith [ht.2])) hf (norm_nonneg _) (Real.sqrt_nonneg _))
  have K : IsCompact (Icc a b ×ˢ Metric.closedBall p R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have uc := Metric.uniformContinuousOn_iff.mp (K.uniformContinuousOn_of_continuous
    (cV.mono (prod_mono_right (subset_univ _))))
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := uc ε hε
  filter_upwards [h δ hδ] with n hn t ht
  refine H _ (ball v (le_max_right _ _) t ht) _ (ball (u n) ((bd n).trans (le_max_left _ _)) t ht) ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact hn t ht

/-- A minimising sequence has a weak limit, and this is a minimum. -/
theorem attained [FiniteDimensional ℝ E] (ab : a < b)
    (cV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) {C : ℝ}
    (low : ∀ t ∈ Icc a b, ∀ x, C ≤ V t x) (p q : E) :
    ∃ f : L2 a b E, path a p f b = q ∧ ∀ g : L2 a b E, path a p g b = q → I V p f ≤ I V p g := by
  have hb := right_mem_Icc.mpr ab.le
  let A := {m | ∃ f : L2 a b E, path a p f b = q ∧ I V p f = m}
  have iV (f : L2 a b E) : IntervalIntegrable (fun t => V t (path a p f t)) volume a b :=
    (continuousPotential cV (continuousPath ab.le f)).intervalIntegrable_of_Icc ab.le
  have below (f : L2 a b E) : C * (b - a) ≤ ∫ t in a..b, V t (path a p f t) := by
    have := integral_mono_on ab.le intervalIntegrable_const (iV f) fun t ht => low t ht _
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have ne : A.Nonempty := by
    let c := (b - a)⁻¹ • (q - p)
    have hc : MemLp (fun _ : ℝ => c) 2 (volume.restrict (Ioc a b)) := memLp_const c
    refine ⟨_, hc.toLp _, ?_, rfl⟩
    rw [path, samePath _ hc.coeFn_toLp hb, intervalIntegral.integral_const,
      smul_inv_smul₀ (sub_pos.mpr ab).ne', add_sub_cancel]
  have bdd : BddBelow A := by
    refine ⟨C * (b - a), ?_⟩
    rintro _ ⟨f, _, rfl⟩
    have := below f
    unfold I
    linarith [sq_nonneg ‖f‖]
  obtain ⟨m, anti, lim, mem⟩ := exists_seq_tendsto_sInf ne bdd
  choose f hf e using mem
  let c := √(2 * (m 0 - C * (b - a)))
  have bd (n) : ‖f n‖ ≤ c := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := anti (Nat.zero_le n)
    have h2 := below (f n)
    have h3 := e n
    unfold I at h3
    linarith
  obtain ⟨d, hd, v, weak⟩ := HilbertSpaces.Weak.weak (𝕜 := ℝ) f c bd
  have unif := uniform (p := p) (fun n => bd (d n)) weak
  have vb : path a p v b = q := by
    refine tendsto_nhds_unique (unif.tendsto_at hb) ?_
    simp_rw [hf]
    exact tendsto_const_nhds
  refine ⟨v, vb, fun g hg => ?_⟩
  suffices I V p v ≤ sInf A from this.trans (csInf_le bdd ⟨g, hg, rfl⟩)
  have cp (n) : ContinuousOn (fun t => V t (path a p (f (d n)) t)) (uIcc a b) := by
    rw [uIcc_of_le ab.le]
    exact continuousPotential cV (continuousPath ab.le _)
  have t1 : Tendsto (fun n => ∫ t in a..b, V t (path a p (f (d n)) t)) atTop
      (𝓝 (∫ t in a..b, V t (path a p v t))) := by
    refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (.of_forall cp) ?_
    rw [uIcc_of_le ab.le]
    exact potential cV (fun n => bd (d n)) unif
  have t2 : Tendsto (fun n => ‖f (d n)‖ ^ 2) atTop
      (𝓝 (2 * (sInf A - ∫ t in a..b, V t (path a p v t)))) := by
    refine (((lim.comp hd.tendsto_atTop).sub t1).const_mul 2).congr fun n => ?_
    rw [Function.comp_apply, ← e (d n)]
    unfold I
    ring
  -- ‖v‖² = lim ⟨x_k', v⟩ ≤ ‖v‖ lim ‖x_k'‖
  let r := √(2 * (sInf A - ∫ t in a..b, V t (path a p v t)))
  have t3 : Tendsto (fun n => ‖f (d n)‖) atTop (𝓝 r) :=
    t2.sqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  have le : ‖v‖ ^ 2 ≤ ‖v‖ * r := by
    rw [← real_inner_self_eq_norm_sq]
    exact le_of_tendsto_of_tendsto' (weak v) (t3.const_mul ‖v‖) fun n => real_inner_le_norm _ _
  have nn := ge_of_tendsto' t2 fun n => sq_nonneg ‖f (d n)‖
  have r2 : r ^ 2 = _ := Real.sq_sqrt nn
  have : ‖v‖ ≤ r := by
    rcases (norm_nonneg v).eq_or_lt with z | z
    · rw [← z]; exact Real.sqrt_nonneg _
    · exact le_of_mul_le_mul_left (by linarith [sq ‖v‖]) z
  have := pow_le_pow_left₀ (norm_nonneg v) this 2
  unfold I
  linarith

/-! ### Step 3 -/

omit [CompleteSpace E] in
/-- The curve x + sη has the velocity x' + sη'. -/
lemma shift (f w : L2 a b E) (s : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    path a p (f + s • w : L2 a b E) t = path a p f t + s • ∫ r in a..t, w r := by
  have e : (f + s • w : L2 a b E) =ᵐ[volume.restrict (Ioc a b)] fun t => f t + s • w t := by
    filter_upwards [Lp.coeFn_add f (s • w), Lp.coeFn_smul s w] with t h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply]
  have i1 := integrableOn f le_rfl ht.1 ht.2
  have i2 : IntervalIntegrable (fun t => s • w t) volume a t :=
    (integrableOn w le_rfl ht.1 ht.2).smul s
  rw [path, samePath _ e ht, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_smul,
    path, add_assoc]

/-- The derivative of J(x+sη) at s = 0, for η the integral of a square integrable function. -/
lemma variation (ab : a ≤ b) (cV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ))
    {Vx : ℝ → E → E} (cVx : ContinuousOn (Function.uncurry Vx) (Icc a b ×ˢ univ))
    (dV : ∀ t ∈ Icc a b, ∀ x, HasGradientAt (V t) (Vx t x) x) (f w : L2 a b E) :
    HasDerivAt (fun s : ℝ => I V p (f + s • w))
      (⟪f, w⟫_ℝ + ∫ t in a..b, ⟪Vx t (path a p f t), ∫ s in a..t, w s⟫_ℝ) 0 := by
  let k := fun t => max a (min t b)
  have ck : Continuous k := by unfold k; fun_prop
  have mk (t) : k t ∈ Icc a b := ⟨le_max_left _ _, max_le ab (min_le_right _ _)⟩
  have ek (t) (ht : t ∈ Icc a b) : k t = t := by simp [k, min_eq_left ht.2, max_eq_right ht.1]
  let W := fun t => ∫ s in a..k t, w s
  let X := fun t => path a p f (k t)
  have cW : Continuous W := by
    have c := continuousOn_primitive_interval' (integrable ab w) left_mem_uIcc
    rw [uIcc_of_le ab] at c
    exact c.comp_continuous ck mk
  have cX : Continuous X := (continuousPath ab f).comp_continuous ck mk
  have cc : Continuous fun z : ℝ × ℝ => (k z.2, X z.2 + z.1 • W z.2) := by fun_prop
  have d := EulerLagrange.underIntegral (fun s t => V (k t) (X t + s • W t))
    (fun s t => ⟪Vx (k t) (X t + s • W t), W t⟫_ℝ)
    (cV.comp_continuous cc fun z => ⟨mk z.2, trivial⟩)
    ((cVx.comp_continuous cc fun z => ⟨mk z.2, trivial⟩).inner (cW.comp continuous_snd))
    (fun s t => by
      have line : HasDerivAt (fun r : ℝ => X t + r • W t) (W t) s := by
        simpa using! ((hasDerivAt_id' s).smul_const (W t)).const_add (X t)
      exact (dV (k t) (mk t) _).hasFDerivAt.comp_hasDerivAt s line) a b 0
  have n : HasDerivAt (fun s : ℝ => 1 / 2 * ‖f + s • w‖ ^ 2) ⟪f, w⟫_ℝ 0 := by
    have line : HasDerivAt (fun r : ℝ => f + r • w) w 0 := by
      simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add f
    refine (line.norm_sq.const_mul (1 / 2)).congr_deriv ?_
    rw [zero_smul, add_zero]
    ring
  refine ((n.add d).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · congr 1
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ab]
    intro t ht
    simp only [X, W, ek t ht, zero_smul, add_zero]
  · change 1 / 2 * ‖f + s • w‖ ^ 2 + (∫ t in a..b, V t (path a p (f + s • w : L2 a b E) t)) =
      1 / 2 * ‖f + s • w‖ ^ 2 + ∫ t in a..b, V (k t) (X t + s • W t)
    rw [add_right_inj]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ab]
    intro t ht
    simp only [X, W, ek t ht]
    rw [shift f w s ht]

/-- A minimum has the velocity P + c almost everywhere, where P' = V_x(t,x). -/
theorem momentum [FiniteDimensional ℝ E] (ab : a < b)
    (cV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ))
    {Vx : ℝ → E → E} (cVx : ContinuousOn (Function.uncurry Vx) (Icc a b ×ˢ univ))
    (dV : ∀ t ∈ Icc a b, ∀ x, HasGradientAt (V t) (Vx t x) x) (f : L2 a b E)
    (hf : path a p f b = q)
    (least : ∀ g : L2 a b E, path a p g b = q → I V p f ≤ I V p g) :
    ∃ c, f =ᵐ[volume.restrict (Ioc a b)] fun t => (∫ s in a..t, Vx s (path a p f s)) + c := by
  have hb := right_mem_Icc.mpr ab.le
  let g := fun t => Vx t (path a p f t)
  have cg : ContinuousOn g (Icc a b) :=
    cVx.comp (continuousOn_id.prodMk (continuousPath ab.le f)) fun _ ht => ⟨ht, trivial⟩
  let P := fun t => ∫ s in a..t, g s
  have cP : ContinuousOn P (Icc a b) := fun t ht =>
    (Contractions.Gronwall.primitive cg ht).continuousWithinAt
  -- the equation for all variations
  have stationary (w : L2 a b E) (w0 : ∫ t in a..b, w t = 0) :
      ⟪f, w⟫_ℝ + ∫ t in a..b, ⟪g t, ∫ s in a..t, w s⟫_ℝ = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (.of_forall fun s => ?_) (variation ab.le cV cVx dV f w)
    rw [zero_smul, add_zero]
    refine least _ ?_
    rw [shift f w s hb, w0, smul_zero, add_zero]
    exact hf
  -- x' - P - c with the mean value c
  have hP : MemLp P 2 (volume.restrict (Ioc a b)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cP
    exact MemLp.of_bound ((cP.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht =>
        hC t (Ioc_subset_Icc_self ht)))
  let c := (b - a)⁻¹ • ((∫ t in a..b, f t) - ∫ t in a..b, P t)
  have hc : MemLp (fun _ : ℝ => c) 2 (volume.restrict (Ioc a b)) := memLp_const c
  let w := f - hP.toLp P - hc.toLp _
  have ew : w =ᵐ[volume.restrict (Ioc a b)] fun t => f t - P t - c := by
    filter_upwards [Lp.coeFn_sub (f - hP.toLp P) (hc.toLp _), Lp.coeFn_sub f (hP.toLp P),
      hP.coeFn_toLp, hc.coeFn_toLp] with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4]
  have iP := cP.intervalIntegrable_of_Icc (μ := volume) ab.le
  have w0 : ∫ t in a..b, w t = 0 := by
    rw [samePath w ew hb, intervalIntegral.integral_sub ((integrable ab.le f).sub iP)
      intervalIntegrable_const, intervalIntegral.integral_sub (integrable ab.le f) iP,
      intervalIntegral.integral_const, smul_inv_smul₀ (sub_pos.mpr ab).ne', sub_self]
  have left (h : ℝ → E) (hh : MemLp h 2 (volume.restrict (Ioc a b))) :
      ⟪hh.toLp h, w⟫_ℝ = ∫ t in a..b, ⟪h t, w t⟫_ℝ := by
    rw [L2.inner_def, integral_of_le ab.le]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with t ht
    rw [ht]
  have eP : ⟪f, w⟫_ℝ = ⟪hP.toLp P, w⟫_ℝ := by
    rw [left P hP]
    linarith [stationary w w0, parts ab.le cg w w0]
  have ec : ⟪hc.toLp _, w⟫_ℝ = 0 := by
    rw [left _ hc]
    have := (innerSL ℝ c).intervalIntegral_comp_comm (integrable ab.le w)
    simp only [innerSL_apply_apply] at this
    rw [this, w0, inner_zero_right]
  have zero : w = 0 := by
    have h : ⟪w, w⟫_ℝ = ⟪f, w⟫_ℝ - ⟪hP.toLp P, w⟫_ℝ - ⟪hc.toLp _, w⟫_ℝ := by
      rw [← inner_sub_left, ← inner_sub_left]
    rw [eP, ec, sub_self, sub_zero] at h
    exact inner_self_eq_zero.mp h
  refine ⟨c, ?_⟩
  have z := Lp.coeFn_zero E 2 (volume.restrict (Ioc a b))
  rw [zero] at ew
  filter_upwards [ew, z] with t h1 h2
  rw [h2, Pi.zero_apply] at h1
  exact (sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h1.symm))

/-- ana.variations.direct.proof. J has a minimum on H, and if V has a continuous gradient in x,
each minimum is twice continuously differentiable with x'' = V_x(t,x). -/
theorem direct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (ab : a < b) {V : ℝ → E → ℝ}
    (cV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) {C : ℝ}
    (low : ∀ t ∈ Icc a b, ∀ x, C ≤ V t x) (p q : E) :
    (∃ x ∈ H a b p q, ∀ y ∈ H a b p q, J a b V x ≤ J a b V y) ∧
    ∀ Vx : ℝ → E → E, ContinuousOn (Function.uncurry Vx) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, ∀ x, HasGradientAt (V t) (Vx t x) x) →
      ∀ x ∈ H a b p q, (∀ y ∈ H a b p q, J a b V x ≤ J a b V y) →
        ContDiffOn ℝ 2 x (Icc a b) ∧ x a = p ∧ x b = q ∧
        ∃ v : ℝ → E, ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t ∧
          HasDerivWithinAt v (Vx t (x t)) (Icc a b) t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  constructor
  · obtain ⟨f, hf, least⟩ := attained ab cV low p q
    refine ⟨path a p f, mem f hf, fun y hy => ?_⟩
    obtain ⟨g, hg, e⟩ := lift hy
    rw [functional ab.le cV f fun _ _ => rfl, functional ab.le cV g hg]
    exact least g (by rw [← hg b hb, e])
  · intro Vx cVx dV x hx least
    obtain ⟨f, hf, e⟩ := lift hx
    have fb : path a p f b = q := by rw [← hf b hb, e]
    obtain ⟨c, hc⟩ := momentum ab cV cVx dV f fb fun g hg => by
      have := least _ (mem g hg)
      rwa [functional ab.le cV f hf, functional ab.le cV g fun _ _ => rfl] at this
    let v := fun t => (∫ s in a..t, Vx s (path a p f s)) + c
    have cg : ContinuousOn (fun t => Vx t (path a p f t)) (Icc a b) :=
      cVx.comp (continuousOn_id.prodMk (continuousPath ab.le f)) fun _ ht => ⟨ht, trivial⟩
    have dv (t) (ht : t ∈ Icc a b) : HasDerivWithinAt v (Vx t (x t)) (Icc a b) t := by
      rw [hf t ht]
      exact (Contractions.Gronwall.primitive cg ht).add_const c
    have cv : ContinuousOn v (Icc a b) := fun t ht => (dv t ht).continuousWithinAt
    have ex (t) (ht : t ∈ Icc a b) : x t = p + ∫ s in a..t, v s := by
      rw [hf t ht, path, samePath f hc ht]
    have dx (t) (ht : t ∈ Icc a b) : HasDerivWithinAt x (v t) (Icc a b) t :=
      ((Contractions.Gronwall.primitive cv ht).const_add p).congr ex (ex t ht)
    have U := uniqueDiffOn_Icc ab
    have cx : ContinuousOn x (Icc a b) := fun t ht => (dx t ht).continuousWithinAt
    have c1 : ContDiffOn ℝ (0 + 1) v (Icc a b) := by
      rw [contDiffOn_succ_iff_derivWithin U]
      exact ⟨fun t ht => (dv t ht).differentiableWithinAt, by simp, contDiffOn_zero.mpr
        ((cVx.comp (continuousOn_id.prodMk cx) fun _ ht => ⟨ht, trivial⟩).congr
          fun t ht => (dv t ht).derivWithin (U t ht))⟩
    have c2 : ContDiffOn ℝ (0 + 1 + 1) x (Icc a b) := by
      rw [contDiffOn_succ_iff_derivWithin U]
      exact ⟨fun t ht => (dx t ht).differentiableWithinAt, by simp,
        c1.congr fun t ht => (dx t ht).derivWithin (U t ht)⟩
    refine ⟨by simpa [one_add_one_eq_two] using c2, ?_, e, v, fun t ht => ⟨dx t ht, dv t ht⟩⟩
    rw [ex a ha, intervalIntegral.integral_same, add_zero]

end Arche.Lessons.Variations.Direct
