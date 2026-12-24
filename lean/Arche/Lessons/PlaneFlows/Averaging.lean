import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.FDeriv.PartialDerivatives
import TauCeti.Analysis.ODE.Nonautonomous

namespace Arche.Lessons.PlaneFlows.Averaging
open Set Filter Topology Metric Function MeasureTheory
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x` solves `x' = V(t, x)` on `I` with values in `U`. -/
def SolvesOn (V : ℝ → E → E) (U : Set E) (x : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, x t ∈ U ∧ HasDerivWithinAt x (V t (x t)) I t

/-- The mean value over a period. -/
def mean (T : ℝ) (f : ℝ → E → E) (x : E) : E := T⁻¹ • ∫ t in (0:ℝ)..T, f t x

/-- The hypotheses on the field, with the derivative in `x` as a linear map. -/
structure Field (T : ℝ) (U : Set E) (f : ℝ → E → E) (f' : ℝ → E → E →L[ℝ] E) : Prop where
  cont : ContinuousOn (uncurry f) (univ ×ˢ U)
  periodic : ∀ t, ∀ x ∈ U, f (t + T) x = f t x
  deriv : ∀ t, ∀ x ∈ U, HasFDerivAt (f t) (f' t x) x
  cont' : ContinuousOn (uncurry f') (univ ×ˢ U)

omit [NormedSpace ℝ E] in
lemma continuous_of_zero {G : Type*} [TopologicalSpace G] [Zero G] {U S : Set E} (hU : IsOpen U)
    (hS : IsClosed S) (hSU : S ⊆ U) {g : ℝ × E → G} (hg : ContinuousOn g (univ ×ˢ U))
    (h0 : ∀ t, ∀ x ∉ S, g (t, x) = 0) : Continuous g := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hx : x ∈ S
  · exact hg.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hSU hx⟩)
  · have : g =ᶠ[𝓝 (t, x)] fun _ => 0 := by
      filter_upwards [(isOpen_univ.prod hS.isOpen_compl).mem_nhds
        (show (t, x) ∈ univ ×ˢ Sᶜ from ⟨trivial, hx⟩)] with p hp using h0 p.1 p.2 hp.2
    exact continuousAt_const.congr this.symm

omit [NormedSpace ℝ E] in
lemma bounded_of_zero {G : Type*} [SeminormedAddCommGroup G] {T : ℝ} (hT : 0 < T) {S : Set E}
    (hS : IsCompact S) {g : ℝ → E → G} (hg : Continuous (uncurry g))
    (per : ∀ t x, g (t + T) x = g t x) (h0 : ∀ t, ∀ x ∉ S, g t x = 0) :
    ∃ C, 0 < C ∧ ∀ t x, ‖g t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := T)).prod hS).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max C 1, by positivity, fun t x => ?_⟩
  by_cases hx : x ∈ S
  · obtain ⟨s, hs, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => g t x)
      (fun t => per t x) hT t
    rw [e]
    exact (hC (s, x) ⟨Ico_subset_Icc_self hs, hx⟩).trans (le_max_left ..)
  · rw [h0 t x hx, norm_zero]; positivity

variable [FiniteDimensional ℝ E]

/-- The field is changed away from a compact set `K ⊆ U`, so that it is defined everywhere,
bounded and has bounded derivatives in `x`. -/
lemma cut {T : ℝ} (hT : 0 < T) {U : Set E} (hU : IsOpen U) {f : ℝ → E → E}
    {f' : ℝ → E → E →L[ℝ] E} (hf : Field T U f f') {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ρ > 0, ∃ (F : ℝ → E → E) (F' : ℝ → E → E →L[ℝ] E), cthickening ρ K ⊆ U ∧
      (∀ t, ∀ x ∈ cthickening ρ K, F t x = f t x) ∧ Field T univ F F' ∧
      ∃ C, 0 < C ∧ ∀ t x, ‖F t x‖ ≤ C ∧ ‖F' t x‖ ≤ C := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, cχ, -, sχ, oχ⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ/2) (E := K))
    (cthickening_subset_thickening' hδ (by linarith) K)
  have ts : tsupport χ ⊆ cthickening δ K :=
    closure_minimal (sχ ▸ thickening_subset_cthickening _ _) isClosed_cthickening
  have cS : IsCompact (tsupport χ) := hK.cthickening.of_isClosed_subset (isClosed_tsupport _) ts
  have SU := ts.trans hδU
  have χ0 (x) (hx : x ∉ tsupport χ) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have χ1 (x) (hx : x ∉ tsupport χ) : fderiv ℝ χ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  let F := fun t x => χ x • f t x
  let F' := fun t x => χ x • f' t x + (ContinuousLinearMap.toSpanSingleton ℝ (f t x)).comp (fderiv ℝ χ x)
  have F0 (t) (x) (hx : x ∉ tsupport χ) : F t x = 0 := by simp [F, χ0 x hx]
  have F0' (t) (x) (hx : x ∉ tsupport χ) : F' t x = 0 := by
    ext v; simp [F', χ0 x hx, χ1 x hx]
  have dF (t x) : HasFDerivAt (F t) (F' t x) x := by
    by_cases hx : x ∈ tsupport χ
    · exact (((cχ.differentiable (by simp)) x).hasFDerivAt.smul
        (hf.deriv t x (SU hx))).congr_fderiv (by ext v; simp [F'])
    · rw [F0' t x hx]
      refine (hasFDerivAt_const (0:E) x).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy using F0 t y hy
  have per (t x) : F (t + T) x = F t x := by
    by_cases hx : x ∈ tsupport χ
    · simp only [F, hf.periodic t x (SU hx)]
    · rw [F0 _ x hx, F0 _ x hx]
  have per' (t x) : F' (t + T) x = F' t x := by
    have : F (t + T) = F t := funext (per t)
    exact (this ▸ dF (t + T) x).unique (dF t x)
  have cF : Continuous (uncurry F) := continuous_of_zero hU (isClosed_tsupport χ) SU
    ((cχ.continuous.comp continuous_snd).continuousOn.smul hf.cont) F0
  have cF' : Continuous (uncurry F') := continuous_of_zero hU (isClosed_tsupport χ) SU
    (((cχ.continuous.comp continuous_snd).continuousOn.smul hf.cont').add
      (((ContinuousLinearMap.toSpanSingletonLIE ℝ E).continuous.comp_continuousOn hf.cont).clm_comp
        ((cχ.continuous_fderiv (by simp)).comp continuous_snd).continuousOn)) F0'
  obtain ⟨C, C0, hC⟩ := bounded_of_zero hT cS cF per F0
  obtain ⟨D, D0, hD⟩ := bounded_of_zero hT cS cF' per' F0'
  refine ⟨δ / 2, by linarith, F, F', (cthickening_mono (by linarith) K).trans hδU, ?_,
    ⟨cF.continuousOn, fun t x _ => per t x, fun t x _ => dF t x, cF'.continuousOn⟩,
    max C D, by positivity,
    fun t x => ⟨(hC t x).trans (le_max_left ..), (hD t x).trans (le_max_right ..)⟩⟩
  intro t x hx
  simp [F, (oχ x).1 hx]

/-- The correction `u(t,x)`, for a field on the whole space. -/
def corr (T : ℝ) (F : ℝ → E → E) (t : ℝ) (x : E) : E := ∫ s in (0:ℝ)..t, (F s x - mean T F x)

/-- Its derivative in `x`. -/
def corr' (T : ℝ) (F' : ℝ → E → E →L[ℝ] E) (t : ℝ) (x : E) : E →L[ℝ] E :=
  ∫ s in (0:ℝ)..t, (F' s x - T⁻¹ • ∫ r in (0:ℝ)..T, F' r x)

section Whole
variable {T : ℝ} {F : ℝ → E → E} {F' : ℝ → E → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- A periodic integrand with mean value `0` has a bounded primitive. -/
lemma primitive_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hT : 0 < T) {g : ℝ → G} (cg : Continuous g) (per : g.Periodic T) {C : ℝ}
    (hC : ∀ t, ‖g t‖ ≤ C) (t : ℝ) :
    ‖∫ s in (0:ℝ)..t, (g s - T⁻¹ • ∫ r in (0:ℝ)..T, g r)‖ ≤ 2 * C * T := by
  set m := T⁻¹ • ∫ r in (0:ℝ)..T, g r with hm
  let P := fun t => ∫ s in (0:ℝ)..t, (g s - m)
  have ii (a b : ℝ) : IntervalIntegrable (fun s => g s - m) volume a b :=
    (cg.sub continuous_const).intervalIntegrable _ _
  have perP : P.Periodic T := by
    intro t
    have q : Function.Periodic (fun s => g s - m) T := fun s => by simp only [per s]
    have a := intervalIntegral.integral_add_adjacent_intervals (ii 0 t) (ii t (t + T))
    have b := q.intervalIntegral_add_eq t 0
    have c : ∫ s in (0:ℝ)..T, (g s - m) = 0 := by
      rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (by simp),
        intervalIntegral.integral_const, sub_zero, hm, smul_smul, mul_inv_cancel₀ hT.ne', one_smul,
        sub_self]
    rw [zero_add, c] at b
    simp only [P]
    rw [← a, b, add_zero]
  have mC : ‖m‖ ≤ C := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (f := g)
      fun s _ => hC s
    rw [hm, norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_le_iff₀ hT]
    rwa [sub_zero, abs_of_pos hT, mul_comm] at this
  obtain ⟨s, hs, e⟩ := perP.exists_mem_Ico₀ hT t
  change ‖P t‖ ≤ _
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
    (f := fun s => g s - m) (C := 2 * C) fun r _ => (norm_sub_le _ _).trans (by linarith [hC r])
  rw [sub_zero, abs_of_nonneg hs.1] at this
  exact this.trans (by have := (norm_nonneg _).trans mC; gcongr; exact hs.2.le)

variable (hF : Field T univ F F')
include hF

omit [FiniteDimensional ℝ E] in
lemma Field.continuous : Continuous (uncurry F) := by
  simpa [continuousOn_univ] using hF.cont

omit [FiniteDimensional ℝ E] in
lemma Field.continuous' : Continuous (uncurry F') := by
  simpa [continuousOn_univ] using hF.cont'

omit [FiniteDimensional ℝ E] in
lemma Field.periodic' (t : ℝ) (x : E) : F' (t + T) x = F' t x := by
  have : F (t + T) = F t := funext fun x => hF.periodic t x trivial
  exact (this ▸ hF.deriv (t + T) x trivial).unique (hF.deriv t x trivial)

/-- Step 1. The correction and its derivative in `x` are bounded. -/
lemma step1 (hT : 0 < T) {C : ℝ} (hC : ∀ t x, ‖F t x‖ ≤ C ∧ ‖F' t x‖ ≤ C) (t : ℝ) (x : E) :
    ‖corr T F t x‖ ≤ 2 * C * T ∧ ‖corr' T F' t x‖ ≤ 2 * C * T :=
  ⟨primitive_bound hT (hF.continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, x)))
      (fun t => hF.periodic t x trivial) (fun t => (hC t x).1) t,
    primitive_bound hT (hF.continuous'.comp (by fun_prop : Continuous fun t : ℝ => (t, x)))
      (fun t => hF.periodic' t x) (fun t => (hC t x).2) t⟩

lemma mean_deriv (x : E) :
    HasFDerivAt (mean T F) (T⁻¹ • ∫ r in (0:ℝ)..T, F' r x) x := by
  have := (intervalIntegral.hasFDerivAt_parametric_primitive_comp (f := fun x t => F t x)
    (f' := fun x t => F' t x) (c := fun _ => T) (x₀ := x) 0
    (hF.continuous.comp continuous_swap) (fun x t => hF.deriv t x trivial)
    (hF.continuous'.comp continuous_swap) (hasFDerivAt_const T x)).const_smul T⁻¹
  exact this.congr_fderiv (by ext v; simp)

omit [FiniteDimensional ℝ E] in
lemma mean_continuous' : Continuous fun x => T⁻¹ • ∫ r in (0:ℝ)..T, F' r x := by
  have c : Continuous fun x => ∫ r in (0:ℝ)..T, F' r x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun x t => F' t x) (hF.continuous'.comp continuous_swap) 0 T
  exact c.const_smul T⁻¹

/-- The total derivative of `u` along a curve `(t, x(t))`. -/
lemma corr_deriv {x : ℝ → E} {v : E} {I : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x v I t) :
    HasDerivWithinAt (fun s => corr T F s (x s))
      (F t (x t) - mean T F (x t) + corr' T F' t (x t) v) I t := by
  have cm : Continuous (mean T F) :=
    continuous_iff_continuousAt.2 fun x => (mean_deriv hF x).continuousAt
  have := (intervalIntegral.hasStrictFDerivAt_parametric_primitive
    (f := fun x t => F t x - mean T F x)
    (f' := fun x t => F' t x - T⁻¹ • ∫ r in (0:ℝ)..T, F' r x) 0
    ((hF.continuous.comp continuous_swap).sub (cm.comp continuous_fst))
    (fun x t => (hF.deriv t x trivial).sub (mean_deriv hF x))
    ((hF.continuous'.comp continuous_swap).sub ((mean_continuous' hF).comp continuous_fst))
    (x t, t)).hasFDerivAt.comp_hasDerivWithinAt (f := fun s => (x s, s)) t
    (hx.prodMk (hasDerivWithinAt_id t I))
  refine this.congr_deriv ?_
  simp [corr', add_comm]

omit [FiniteDimensional ℝ E] in
lemma lipschitz {C : ℝ} (hC : ∀ t x, ‖F t x‖ ≤ C ∧ ‖F' t x‖ ≤ C) (t : ℝ) :
    LipschitzWith C.toNNReal (F t) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun x => (hF.deriv t x trivial).differentiableAt) fun x => ?_
  rw [(hF.deriv t x trivial).fderiv, ← NNReal.coe_le_coe]
  exact (hC t x).2.trans (Real.le_coe_toNNReal C)

/-- Step 2. The corrected function is an approximate solution. -/
lemma step2 {ξ : ℝ → E} {L C D ε : ℝ} (hC : ∀ t x, ‖F t x‖ ≤ C ∧ ‖F' t x‖ ≤ C)
    (C0 : 0 < C) (hT : 0 < T) (hD : D = 2 * C * T) (e0 : 0 < ε)
    (hξ : ∀ τ ∈ Icc 0 L, HasDerivWithinAt ξ (mean T F (ξ τ)) (Icc 0 L) τ) {t : ℝ}
    (ht : t ∈ Icc 0 (L / ε)) :
    ∃ v, HasDerivWithinAt (fun t => ξ (ε * t) + ε • corr T F t (ξ (ε * t))) v
        (Icc 0 (L / ε)) t ∧
      ‖v - ε • F t (ξ (ε * t) + ε • corr T F t (ξ (ε * t)))‖ ≤ (C * D + D * C) * ε ^ 2 := by
  have maps : MapsTo (fun t => ε * t) (Icc 0 (L / ε)) (Icc 0 L) := fun s hs =>
    ⟨mul_nonneg e0.le hs.1, by have := hs.2; rw [le_div_iff₀ e0] at this; linarith⟩
  have dξ : HasDerivWithinAt (fun t => ξ (ε * t)) (ε • mean T F (ξ (ε * t))) (Icc 0 (L / ε)) t := by
    have := (hξ _ (maps ht)).scomp t (((hasDerivAt_id t).const_mul ε).hasDerivWithinAt) maps
    simpa [comp_def] using this
  set q := ξ (ε * t) with hq
  refine ⟨_, dξ.add ((corr_deriv hF dξ).const_smul ε), ?_⟩
  obtain ⟨u1, u2⟩ := step1 hF hT hC t q
  rw [← hD] at u1 u2
  have lip : ‖F t q - F t (q + ε • corr T F t q)‖ ≤ C * (ε * D) := by
    have := (lipschitz hF hC t).norm_sub_le q (q + ε • corr T F t q)
    rw [Real.coe_toNNReal _ C0.le, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg e0.le] at this
    exact this.trans (by gcongr)
  have mC : ‖mean T F q‖ ≤ C := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun t => F t q) fun s _ => (hC s q).1
    rw [mean, norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_le_iff₀ hT]
    rwa [sub_zero, abs_of_pos hT, mul_comm] at this
  have D0 : 0 ≤ D := (norm_nonneg _).trans u1
  rw [← hq, show ε • mean T F q + ε • (F t q - mean T F q + corr' T F' t q (ε • mean T F q)) -
      ε • F t (q + ε • corr T F t q) = ε • (F t q - F t (q + ε • corr T F t q)) +
        ε ^ 2 • corr' T F' t q (mean T F q) by rw [map_smul]; module]
  calc _ ≤ ε * (C * (ε * D)) + ε ^ 2 * (D * C) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg e0.le, Real.norm_of_nonneg (sq_nonneg ε)]
        gcongr
        exact ((corr' T F' t q).le_opNorm _).trans (by gcongr)
    _ = _ := by ring
end Whole

/-- Uniqueness for the given field on the open set `U`. -/
lemma unique {T : ℝ} (hT : 0 < T) {U : Set E} (hU : IsOpen U) {f : ℝ → E → E}
    {f' : ℝ → E → E →L[ℝ] E} (hf : Field T U f f') (ε : ℝ) {x z : ℝ → E} {b : ℝ} (hb : 0 ≤ b)
    (hx : SolvesOn (fun t y => ε • f t y) U x (Icc 0 b))
    (hz : SolvesOn (fun t y => ε • f t y) U z (Icc 0 b)) (h : x 0 = z 0) : EqOn x z (Icc 0 b) := by
  refine isPreconnected_Icc.ode_eqOn (V := fun p => ε • f p.1 p.2) (fun t ht => ?_)
    (left_mem_Icc.2 hb) h (fun t ht => (hx t ht).2) (fun t ht => (hz t ht).2)
  obtain ⟨ρ, ρ0, F, F', -, e, hF, C, -, hC⟩ := cut hT hU hf isCompact_singleton
    (singleton_subset_iff.2 (hx t ht).1)
  refine ⟨‖ε‖₊ * C.toNNReal, univ ×ˢ cthickening ρ {x t}, prod_mem_nhds univ_mem
    (mem_of_superset (isOpen_thickening.mem_nhds (self_subset_thickening ρ0 _ rfl))
      (thickening_subset_cthickening _ _)), ?_⟩
  intro r y hy w hw
  have := ((lipschitzWith_smul ε).comp (lipschitz hF hC r)) y w
  simpa only [comp_def, e r y hy.2, e r w hw.2] using this

/-- Step 3. The theorem with the derivative in `x` as a linear map. -/
theorem core {T : ℝ} (hT : 0 < T) {U : Set E} (hU : IsOpen U) {f : ℝ → E → E}
    {f' : ℝ → E → E →L[ℝ] E} (hf : Field T U f f') {L : ℝ} (hL : 0 < L) {ξ : ℝ → E}
    (hξ : SolvesOn (fun _ => mean T f) U ξ (Icc 0 L)) :
    ∃ ε₀ > 0, ∃ C, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ x, SolvesOn (fun t y => ε • f t y) U x (Icc 0 (L / ε)) ∧ x 0 = ξ 0 ∧
        (∀ z, SolvesOn (fun t y => ε • f t y) U z (Icc 0 (L / ε)) → z 0 = ξ 0 →
          EqOn z x (Icc 0 (L / ε))) ∧
        ∀ t ∈ Icc 0 (L / ε), ‖x t - ξ (ε * t)‖ ≤ C * ε := by
  have cξ : ContinuousOn ξ (Icc 0 L) := fun t ht => (hξ t ht).2.continuousWithinAt
  let K := ξ '' Icc 0 L
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn cξ
  obtain ⟨ρ, ρ0, F, F', ρU, e, hF, C, C0, hC⟩ := cut hT hU hf hK
    (by rintro _ ⟨t, ht, rfl⟩; exact (hξ t ht).1)
  have hξ' : ∀ τ ∈ Icc 0 L, HasDerivWithinAt ξ (mean T F (ξ τ)) (Icc 0 L) τ := by
    intro τ hτ
    have : mean T F (ξ τ) = mean T f (ξ τ) := by
      simp only [mean, e _ _ (self_subset_cthickening _ (mem_image_of_mem ξ hτ))]
    rw [this]; exact (hξ τ hτ).2
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * C * T := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  let C₂ := C * D + D * C
  let C₃ := C₂ / C * (Real.exp (C * L) - 1)
  have ex : 0 ≤ Real.exp (C * L) - 1 := by
    have := Real.one_le_exp (show 0 ≤ C * L by positivity); linarith
  have C30 : 0 ≤ C₃ := by positivity
  refine ⟨ρ / (4 * (D + C₃)), by positivity, C₃ + D, fun ε e0 he => ?_⟩
  have small : ε * D + ε * C₃ ≤ ρ / 4 := by
    rw [le_div_iff₀ (by positivity)] at he; linarith
  let v := fun t y => ε • F t y
  have lv (t) : LipschitzWith (‖ε‖₊ * C.toNNReal) (v t) :=
    (lipschitzWith_smul ε).comp (lipschitz hF hC t)
  have cv (y) : Continuous fun t => v t y :=
    (hF.continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, y))).const_smul ε
  let x := ODE.nonautonomousSolution v cv lv 0 (ξ 0)
  have x0 : x 0 = ξ 0 := ODE.nonautonomousSolution_self ..
  have dx (t) : HasDerivAt x (v t (x t)) t := ODE.hasDerivAt_nonautonomousSolution ..
  let y := fun t => ξ (ε * t) + ε • corr T F t (ξ (ε * t))
  have hb : 0 ≤ L / ε := by positivity
  choose! y' dy' hy' using fun t (ht : t ∈ Icc 0 (L / ε)) =>
    step2 hF hC C0 hT hD e0 hξ' ht
  have near (t) (ht : t ∈ Icc 0 (L / ε)) : ‖x t - y t‖ ≤ C₃ * ε := by
    have := dist_le_of_approx_trajectories_ODE (v := v) (K := ‖ε‖₊ * C.toNNReal) (f := x) (g := y)
      (f' := fun t => v t (x t)) (g' := y') (a := 0) (b := L / ε) (εf := 0) (εg := C₂ * ε ^ 2)
      (δ := 0) lv (fun t _ => (dx t).continuousAt.continuousWithinAt)
      (fun t _ => (dx t).hasDerivWithinAt) (fun t _ => by simp)
      (fun t ht => (dy' t ht).continuousWithinAt)
      (fun t ht => (dy' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => by rw [dist_eq_norm]; exact hy' t (Ico_subset_Icc_self ht))
      (by simp [x0, y, corr]) t ht
    have K0 : ((‖ε‖₊ * C.toNNReal : ℝ≥0) : ℝ) = ε * C := by
      simp [abs_of_pos e0, C0.le]
    rw [dist_eq_norm, K0, gronwallBound_of_K_ne_0 (by positivity)] at this
    refine this.trans ?_
    have et : ε * C * (t - 0) ≤ C * L := by
      have := ht.2; rw [le_div_iff₀ e0] at this
      nlinarith
    have := Real.exp_le_exp.2 et
    calc _ = C₂ * ε / C * (Real.exp (ε * C * (t - 0)) - 1) := by field_simp; ring
      _ ≤ C₂ * ε / C * (Real.exp (C * L) - 1) := by gcongr
      _ = _ := by simp only [C₃]; ring
  have maps (t) (ht : t ∈ Icc 0 (L / ε)) : ε * t ∈ Icc 0 L :=
    ⟨mul_nonneg e0.le ht.1, by have := ht.2; rw [le_div_iff₀ e0] at this; linarith⟩
  have yξ (t) : ‖y t - ξ (ε * t)‖ ≤ ε * D := by
    simp only [y, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg e0.le]
    have := (step1 hF hT hC t (ξ (ε * t))).1
    rw [← hD] at this; gcongr
  have xξ (t) (ht : t ∈ Icc 0 (L / ε)) : ‖x t - ξ (ε * t)‖ ≤ (C₃ + D) * ε := by
    have := norm_add_le (x t - y t) (y t - ξ (ε * t))
    rw [sub_add_sub_cancel] at this
    linarith [near t ht, yξ t]
  have inside (t) (ht : t ∈ Icc 0 (L / ε)) : x t ∈ cthickening ρ K :=
    mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem ξ (maps t ht))
      (by rw [dist_eq_norm]; linarith [xξ t ht])
  have hx : SolvesOn (fun t y => ε • f t y) U x (Icc 0 (L / ε)) := fun t ht =>
    ⟨ρU (inside t ht), by
      change HasDerivWithinAt x (ε • f t (x t)) _ _
      rw [← e t _ (inside t ht)]; exact (dx t).hasDerivWithinAt⟩
  exact ⟨x, hx, x0, fun z hz z0 => unique hT hU hf ε hb hz hx (z0.trans x0.symm), xξ⟩

/-- ana.plane-flows.averaging.proof. The field is given on `ℝ × U` with `U ⊆ ℝⁿ` open, and `g i` is
its partial derivative with respect to the coordinate `i` of `x`. -/
theorem averaging {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {T : ℝ} (hT : 0 < T)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn (uncurry f) (univ ×ˢ U)) (per : ∀ t, ∀ x ∈ U, f (t + T) x = f t x)
    {g : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i t, ∀ x ∈ U,
      HasDerivAt (fun r : ℝ => f t (x + r • EuclideanSpace.single i 1)) (g i t x) 0)
    (cg : ∀ i, ContinuousOn (uncurry (g i)) (univ ×ˢ U))
    {L : ℝ} (hL : 0 < L) {ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hξ : SolvesOn (fun _ x => T⁻¹ • ∫ t in (0:ℝ)..T, f t x) U ξ (Icc 0 L)) :
    ∃ ε₀ > 0, ∃ C, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ x, SolvesOn (fun t y => ε • f t y) U x (Icc 0 (L / ε)) ∧ x 0 = ξ 0 ∧
        (∀ z, SolvesOn (fun t y => ε • f t y) U z (Icc 0 (L / ε)) → z 0 = ξ 0 →
          EqOn z x (Icc 0 (L / ε))) ∧
        ∀ t ∈ Icc 0 (L / ε), ‖x t - ξ (ε * t)‖ ≤ C * ε := by
  have sec (i) (t : ℝ) : ContinuousOn (g i t) U :=
    (cg i).comp (by fun_prop : ContinuousOn (fun x => (t, x)) U) fun x hx => ⟨trivial, hx⟩
  refine core hT hU (f' := fun t x => ((ContinuousLinearEquiv.piRing (𝕜 := ℝ) (Fin n)).symm
    fun i => g i t x).comp (EuclideanSpace.equiv (Fin n) ℝ :
      EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ)) ⟨hf, per, fun t x hx => ?_, ?_⟩ hL hξ
  · exact (TauCeti.hasStrictFDerivAt_of_hasDerivAt_single
      (eventually_of_mem (hU.mem_nhds hx) fun y hy i => hg i t y hy)
      fun i => (sec i t).continuousAt (hU.mem_nhds hx)).hasFDerivAt
  · refine ContinuousOn.clm_comp ?_ continuousOn_const
    exact (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (Fin n)).symm.continuous.comp_continuousOn
      (continuousOn_pi.2 fun i => cg i)
end
end Arche.Lessons.PlaneFlows.Averaging
