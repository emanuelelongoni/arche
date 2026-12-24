import Arche.Lessons.PlaneFlows.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Lemmas on the derivative of a function along solutions. -/

open Set Filter Topology Metric
namespace Arche.Lessons.PlaneFlows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `V̇(x) = ⟨∇V(x), f(x)⟩`. -/
noncomputable def lie (f : E → E) (V : E → ℝ) (x : E) : ℝ := inner ℝ (gradient V x) (f x)

variable {f : E → E} {V : E → ℝ} {U : Set E} {x : ℝ → E} {I : Set ℝ}

lemma lie_eq (y : E) : lie f V y = fderiv ℝ V y (f y) := by
  simp [lie, gradient]

lemma lie_continuousOn (hU : IsOpen U) (hf : ContinuousOn f U) (hV : ContDiffOn ℝ 1 V U) :
    ContinuousOn (lie f V) U := by
  have : ContinuousOn (fun y => fderiv ℝ V y (f y)) U :=
    (hV.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hf
  exact this.congr fun y _ => lie_eq y

/-- The chain rule along a solution. -/
lemma IsSol.chain (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hx : IsSol f U x I) {t : ℝ}
    (ht : t ∈ I) : HasDerivWithinAt (fun t => V (x t)) (lie f V (x t)) I t := by
  rw [lie_eq]
  exact (((hV.differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds (hx t ht).1)).hasFDerivAt).comp_hasDerivWithinAt t (hx t ht).2

/-- If `V̇ ≤ -c` along a solution, then `V(x(t)) + c t` does not increase. -/
lemma IsSol.antitone (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hx : IsSol f U x I)
    (hI : Convex ℝ I) {c : ℝ} (h : ∀ t ∈ I, lie f V (x t) ≤ -c) :
    AntitoneOn (fun t => V (x t) + c * t) I := by
  have d (t) (ht : t ∈ I) : HasDerivWithinAt (fun t => V (x t) + c * t) (lie f V (x t) + c * 1) I t :=
    (hx.chain hU hV ht).add ((hasDerivWithinAt_id t I).const_mul c)
  refine antitoneOn_of_deriv_nonpos hI (fun t ht => (d t ht).continuousWithinAt)
    (fun t ht => ((d t (interior_subset ht)).mono interior_subset).differentiableWithinAt)
    fun t ht => ?_
  rw [((d t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)).deriv]
  linarith [h t (interior_subset ht)]

lemma IsSol.antitone' (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hx : IsSol f U x I)
    (hI : Convex ℝ I) (h : ∀ t ∈ I, lie f V (x t) ≤ 0) : AntitoneOn (fun t => V (x t)) I := by
  simpa using hx.antitone hU hV hI (c := 0) (by simpa using h)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- A bounded function that does not increase on `[0, ∞)` has a limit. -/
lemma tendsto_of_antitone {g : ℝ → ℝ} (hg : AntitoneOn g (Ici 0)) {b : ℝ}
    (hb : ∀ t, 0 ≤ t → b ≤ g t) :
    ∃ l, b ≤ l ∧ (∀ t, 0 ≤ t → l ≤ g t) ∧ Tendsto g atTop (𝓝 l) := by
  let k := fun t => g (max t 0)
  have ak : Antitone k := fun s t h => hg (le_max_right s 0) (le_max_right t 0)
    (max_le_max_right 0 h)
  have bk : BddBelow (range k) := ⟨b, by rintro _ ⟨t, rfl⟩; exact hb _ (le_max_right ..)⟩
  refine ⟨⨅ t, k t, le_ciInf fun t => hb _ (le_max_right ..), fun t ht => ?_,
    (tendsto_atTop_ciInf ak bk).congr' ?_⟩
  · simpa [k, ht] using ciInf_le bk t
  · filter_upwards [eventually_ge_atTop 0] with t ht
    simp [k, ht]

/-- A curve in the Euclidean plane is differentiated in each coordinate. -/
lemma hasDerivWithinAt_pair {a b : ℝ → ℝ} {a' b' t : ℝ} {I : Set ℝ}
    (ha : HasDerivWithinAt a a' I t) (hb : HasDerivWithinAt b b' I t) :
    HasDerivWithinAt (fun t => (!₂[a t, b t] : EuclideanSpace ℝ (Fin 2))) !₂[a', b'] I t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  fin_cases i
  · exact ha.hasFDerivWithinAt.congr_fderiv (by ext; simp)
  · exact hb.hasFDerivWithinAt.congr_fderiv (by ext; simp)

/-- The coordinates of a curve in the Euclidean plane. -/
lemma hasDerivWithinAt_coord {z : ℝ → EuclideanSpace ℝ (Fin 2)} {z' : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} {I : Set ℝ} (h : HasDerivWithinAt z z' I t) (i : Fin 2) :
    HasDerivWithinAt (fun t => z t i) (z' i) I t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t h

lemma contDiff_coord {n : WithTop ℕ∞} (i : Fin 2) :
    ContDiff ℝ n fun p : EuclideanSpace ℝ (Fin 2) => p i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma hasFDerivAt_coord (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => p i) (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- A field in the Euclidean plane is smooth if both components are. -/
lemma contDiffOn_pair {n : WithTop ℕ∞} {a b : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (ha : ContDiffOn ℝ n a U) (hb : ContDiffOn ℝ n b U) :
    ContDiffOn ℝ n (fun y => (!₂[a y, b y] : EuclideanSpace ℝ (Fin 2))) U := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

/-- A continuously differentiable plane curve that avoids `0` has a differentiable angle. -/
lemma exists_angle {X Y X' Y' : ℝ → ℝ} (hX : ∀ t, HasDerivAt X (X' t) t)
    (hY : ∀ t, HasDerivAt Y (Y' t) t) (cX : Continuous X') (cY : Continuous Y')
    (ne : ∀ t, X t ^ 2 + Y t ^ 2 ≠ 0) :
    ∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ ((X t * Y' t - Y t * X' t) / (X t ^ 2 + Y t ^ 2)) t) ∧
      ∀ t, X t = √(X t ^ 2 + Y t ^ 2) * Real.cos (θ t) ∧
        Y t = √(X t ^ 2 + Y t ^ 2) * Real.sin (θ t) := by
  let w := fun t => (X t : ℂ) + Y t * Complex.I
  let w' := fun t => (X' t : ℂ) + Y' t * Complex.I
  have dw (t) : HasDerivAt w (w' t) t := (hX t).ofReal_comp.add ((hY t).ofReal_comp.mul_const _)
  have cw : Continuous w := continuous_iff_continuousAt.2 fun t => (dw t).continuousAt
  have cw' : Continuous w' := by fun_prop
  have nsq (t) : Complex.normSq (w t) = X t ^ 2 + Y t ^ 2 := by simp [w, Complex.normSq_apply, sq]
  have w0 (t) : w t ≠ 0 := fun h => ne t (by rw [← nsq, h, map_zero])
  let L := fun t => Complex.log (w 0) + ∫ s in (0:ℝ)..t, w' s / w s
  have cq : Continuous fun s => w' s / w s := cw'.div cw w0
  have dL (t) : HasDerivAt L (w' t / w t) t := (cq.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have e (t) : w t = Complex.exp (L t) := by
    have d (t) : HasDerivAt (fun t => w t * Complex.exp (-L t)) 0 t := by
      refine ((dw t).mul (dL t).neg.cexp).congr_deriv ?_
      have := w0 t
      field_simp; ring
    have c := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
    have h0 : w 0 * Complex.exp (-L 0) = 1 := by
      simp only [L, intervalIntegral.integral_same, add_zero]
      rw [Complex.exp_neg, Complex.exp_log (w0 0), mul_inv_cancel₀ (w0 0)]
    rw [h0, Complex.exp_neg, mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at c
    exact c
  refine ⟨fun t => (L t).im, fun t => ?_, fun t => ?_⟩
  · refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (dL t)).congr_deriv ?_
    rw [Complex.imCLM_apply, Complex.div_im, nsq]
    simp [w, w']
    ring
  · have n : √(X t ^ 2 + Y t ^ 2) = Real.exp (L t).re := by
      rw [← nsq, ← Complex.norm_def, e, Complex.norm_exp]
    rw [n]
    have re := congrArg Complex.re (e t)
    have im := congrArg Complex.im (e t)
    rw [Complex.exp_re] at re
    rw [Complex.exp_im] at im
    constructor
    · simpa [w] using re
    · simpa [w] using im

/-- The coordinates of a curve in `ℝ × ℝ`. -/
lemma hasDerivWithinAt_fst {z : ℝ → ℝ × ℝ} {z' : ℝ × ℝ} {t : ℝ} {I : Set ℝ}
    (h : HasDerivWithinAt z z' I t) : HasDerivWithinAt (fun t => (z t).1) z'.1 I t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

lemma hasDerivWithinAt_snd {z : ℝ → ℝ × ℝ} {z' : ℝ × ℝ} {t : ℝ} {I : Set ℝ}
    (h : HasDerivWithinAt z z' I t) : HasDerivWithinAt (fun t => (z t).2) z'.2 I t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

/-- A function with derivative `0` on an interval is constant there. -/
lemma const_of_deriv_zero {g : ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (h : ∀ t ∈ J, HasDerivWithinAt g 0 J t) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : g t = g s := by
  have := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h (by simp) hs ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

/-- If there is a solution on `[0, T]` for each `T`, there is one on `[0, ∞)`. -/
lemma exists_of_finite {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G → G}
    {U : Set G} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {y : G}
    (h : ∀ T, 0 ≤ T → ∃ x, IsSol f U x (Icc 0 T) ∧ x 0 = y) :
    ∃ x, IsSol f U x (Ici 0) ∧ x 0 = y := by
  choose! x hx x0 using h
  have agree {S T t : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (h0 : 0 ≤ t) (h1 : t ≤ S) (h2 : t ≤ T) :
      x S t = x T t :=
    ((hx S hS).mono (Icc_subset_Icc_right h1)).eqOn hU hf ((hx T hT).mono (Icc_subset_Icc_right h2))
      isPreconnected_Icc ⟨le_rfl, h0⟩ ((x0 S hS).trans (x0 T hT).symm) ⟨h0, le_rfl⟩
  refine ⟨fun t => x (|t|) t, fun t ht => ?_, by simpa using x0 0 le_rfl⟩
  have ht : 0 ≤ t := ht
  have e (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ t + 1) : x |s| s = x (t + 1) s :=
    agree (abs_nonneg s) (by linarith) h0 (le_abs_self s) h1
  have d := hx (t + 1) (by linarith) t ⟨ht, by linarith⟩
  simp only [e t ht (by linarith)]
  refine ⟨d.1, ((d.2.mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ (e t ht (by linarith)))⟩
  · exact mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp, fun s hs => ⟨hs.2, hs.1.le⟩⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))]
      with s h0 h1 using e s h0 h1.le

end Arche.Lessons.PlaneFlows
