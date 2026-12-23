import Arche.Lessons.Distributions.Exchange
open Set Filter TopologicalSpace MeasureTheory Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared Arche.Lessons.Distributions.Higher
open Arche.Lessons.Distributions.Mollifier Arche.Lessons.Distributions.Smoothing
open Arche.Lessons.Distributions.Exchange
namespace Arche.Lessons.Distributions.SmoothingLimits

/-!
# The averages `T_ε` converge to `T`

Parts (b), (c) and (d) of `ana.distributions.smoothing`, and the whole statement.
-/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E] {U : Opens E}
  {ρ : E → ℂ}

omit [NormedSpace ℝ E] [Coord n E] in
/-- If `x` lies in a set `K` and `y` not in its closed `ε`-neighbourhood, then `|x - y| > ε`. -/
lemma lt_norm_sub {K : Set E} {ε : ℝ} {x y : E} (hx : x ∈ K) (hy : y ∉ cthickening ε K) :
    ε < ‖x - y‖ := by
  by_contra! H
  exact hy (mem_cthickening_of_dist_le y x ε K hx (by rwa [dist_comm, dist_eq_norm]))

variable [FiniteDimensional ℝ E]

omit [Coord n E] in
/-- The closed `ε`-neighbourhood of a compact subset of `U_ε` lies in `U`. -/
lemma thick_sub {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (h : K ⊆ (shrink U ε : Set E)) :
    cthickening ε K ⊆ (U : Set E) := by
  rw [hK.cthickening_eq_biUnion_closedBall hε.le]
  exact iUnion₂_subset fun x hx => (h hx).2

/-- The function `Φ(x,y) = φ(x) ρ_ε(x - y)` of Step 2. -/
lemma family (hs : ContDiff ℝ ∞ ρ) (hz : ∀ x, 1 ≤ ‖x‖ → ρ x = 0) {ε : ℝ} (hε : 0 < ε)
    (φ : Test (shrink U ε)) : Family U (tsupport φ) (cthickening ε (tsupport φ))
      fun x y => φ x * scale ρ ε (x - y) := by
  have := FiniteDimensional.proper_real E
  refine ⟨?_, φ.compact, φ.compact.isCompact.cthickening, thick_sub φ.compact hε φ.support, ?_⟩
  · exact (φ.smooth.comp contDiff_fst).mul
      ((scale_smooth hs ε).comp (contDiff_fst.sub contDiff_snd))
  · intro x y h
    by_cases hx : x ∈ tsupport φ
    · rw [scale_zero hz hε (lt_norm_sub hx (h.resolve_left (not_not.2 hx))).le, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Part (b). `∫ T_ε φ = T(φ * ρ_ε)` for the test functions `φ` on `U_ε`. -/
theorem integral_smooth (T : Distr U) (hs : ContDiff ℝ ∞ ρ) (hz : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    (hev : ∀ x, ρ (-x) = ρ x) {ε : ℝ} (hε : 0 < ε) (φ : Test (shrink U ε)) :
    ∃ h : (fun y => ∫ x, φ x * scale ρ ε (y - x)) ∈ testSpace U,
      ∫ x in shrink U ε, smooth T ρ ε x * φ x = T ⟨_, h⟩ := by
  let F := family hs hz hε φ
  have e : (fun y => ∫ x, φ x * scale ρ ε (y - x)) = F.integral := by
    ext y
    rw [F.integral_apply]
    congr 1; ext x
    rw [scale, scale, ← hev (ε⁻¹ • (x - y)), ← smul_neg, neg_sub]
  refine ⟨e ▸ F.integral.2, ?_⟩
  have e' : (⟨_, e ▸ F.integral.2⟩ : Test U) = F.integral := Subtype.ext e
  rw [e', ← F.exchange T, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [φ.zero_off x hx, mul_zero]]
  congr 1; ext x
  by_cases hx : x ∈ tsupport φ
  · have hx' := φ.support hx
    rw [smooth, average_eq T (scale_small hs hz hε) hx', mul_comm, ← smul_eq_mul, ← map_smul]
    rfl
  · rw [F.slice_zero hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
    exact (map_zero T.1).symm

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
lemma W_translate (g : E → ℂ) (z : E) (w : List (Fin n)) :
    W w (fun y => g (y - z)) = fun y => W w g (y - z) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [W_cons, ih]
    ext y
    simp only [pd]
    rw [fderiv_comp_sub (f := W w g)]
    rfl

/-- `∂^α (φ * ρ_ε) = (∂^α φ) * ρ_ε`. -/
lemma W_avg (hs : ContDiff ℝ ∞ ρ) (hz : ∀ x, 1 ≤ ‖x‖ → ρ x = 0) {ε : ℝ} (hε : 0 < ε) (φ : Test U)
    (w : List (Fin n)) : W w (avg ρ ε φ) = avg ρ ε (W w φ) := by
  have := FiniteDimensional.proper_real E
  have F : Family (⊤ : Opens E) (closedBall 0 ε) (cthickening ε (tsupport φ))
      fun z y => scale ρ ε z * φ (y - z) := by
    refine ⟨?_, isCompact_closedBall _ _, φ.compact.isCompact.cthickening, fun _ _ => trivial, ?_⟩
    · exact ((scale_smooth hs ε).comp contDiff_fst).mul (φ.smooth.comp (contDiff_snd.sub contDiff_fst))
    · intro z y h
      by_cases hc : z ∈ closedBall (0 : E) ε
      · have hy := h.resolve_left (not_not.2 hc)
        have : y - z ∉ tsupport φ := fun H => by
          have h1 := lt_norm_sub H hy
          rw [show y - z - y = -z by abel, norm_neg] at h1
          exact absurd (by simpa using hc) (not_le.2 h1)
        rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
      · rw [scale_zero hz hε (by simpa using (not_le.1 (by simpa using hc)).le), zero_mul]
  have sub (k : E → ℂ) : avg ρ ε k = fun y => ∫ z, scale ρ ε z * k (y - z) := by
    ext y
    rw [avg, ← integral_sub_left_eq_self _ volume y]
    congr 1; ext z
    rw [sub_sub_cancel, mul_comm]
  rw [sub, sub, F.integral_smooth.2 w]
  ext y
  congr 1; ext z
  have : (fun y => scale ρ ε z * φ (y - z)) = scale ρ ε z • fun y => φ (y - z) := rfl
  rw [this, W_const_smul, W_translate]
  rfl

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Step 3. For small `ε` the test function `φ` lies in `𝒟(U_ε)`. -/
lemma eventually_support (φ : Test U) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    tsupport φ ⊆ (shrink U ε : Set E) := by
  obtain ⟨δ, hδ, h⟩ := φ.compact.isCompact.exists_cthickening_subset_open U.isOpen φ.support
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε x hx
  exact ⟨φ.support hx, ((closedBall_subset_cthickening hx ε).trans
    (cthickening_mono hε.2 _)).trans h⟩

/-- Part (c). `∫ T_ε φ → T(φ)` for `ε → 0`. -/
theorem tendsto_smooth (T : Distr U) (hs : ContDiff ℝ ∞ ρ) (hz : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    (hev : ∀ x, ρ (-x) = ρ x) (h1 : ∫ x, ρ x = 1) (φ : Test U) :
    Tendsto (fun ε => ∫ x in shrink U ε, smooth T ρ ε x * φ x) (𝓝[>] (0 : ℝ)) (𝓝 (T φ)) := by
  have := FiniteDimensional.proper_real E
  classical
  obtain ⟨δ, hδ, hδU⟩ := φ.compact.isCompact.exists_cthickening_subset_open U.isOpen φ.support
  let ψ (ε : ℝ) : Test U := if h : avg ρ ε φ ∈ testSpace U then ⟨_, h⟩ else φ
  have good : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (ψ ε : E → ℂ) = avg ρ ε φ ∧
      ∫ x in shrink U ε, smooth T ρ ε x * φ x = T (ψ ε) := by
    filter_upwards [eventually_support φ, self_mem_nhdsWithin] with ε h1 hε
    obtain ⟨h, e⟩ := integral_smooth T hs hz hev hε ⟨φ, φ.smooth, φ.compact, h1⟩
    have h' : avg ρ ε φ ∈ testSpace U := h
    have e' : ψ ε = ⟨_, h'⟩ := dite_eq_left h'
    exact ⟨by rw [e'], by rw [e']; exact e⟩
  refine Tendsto.congr' (f₁ := fun ε => T (ψ ε)) (good.mono fun ε h => h.2.symm) ?_
  -- All `φ * ρ_ε` are `0` outside of one compact subset of `U`.
  refine tendsto_apply T φ.compact.isCompact.cthickening hδU ?_ fun N => ?_
  · filter_upwards [good, Ioc_mem_nhdsGT hδ] with ε hg hε x hx
    rw [hg.1, image_eq_zero_of_notMem_tsupport fun H => hx (self_subset_cthickening _ H)]
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport φ
    · have := lt_norm_sub hy hx
      rw [norm_sub_rev] at this
      simp [scale_zero hz hε.1 (hε.2.trans this.le)]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  -- The averages of `∂^α φ` converge uniformly to `∂^α φ`.
  · rw [Metric.tendsto_nhds]
    intro η hη
    let M := ∫ y, ‖ρ y‖
    have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
    have hκ : 0 < η / 2 / (M + 1) := by positivity
    have unif : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ α : {α : Fin n → ℕ // order α ≤ N}, ∀ x y : E,
        ‖x - y‖ < ε → ‖D α.1 φ y - D α.1 φ x‖ ≤ η / 2 / (M + 1) := by
      refine eventually_all.2 fun α => ?_
      have cs : HasCompactSupport (D α.1 φ) :=
        φ.compact.of_isClosed_subset (isClosed_tsupport _) (W_support _ _)
      obtain ⟨r, hr, hu⟩ := Metric.uniformContinuous_iff.1
        (cs.uniformContinuous_of_continuous (D_smooth φ.smooth α.1).continuous) _ hκ
      filter_upwards [Ioo_mem_nhdsGT hr] with ε hε x y hxy
      rw [← dist_eq_norm]
      exact (hu (by rw [dist_comm, dist_eq_norm]; exact hxy.trans hε.2)).le
    filter_upwards [good, unif, self_mem_nhdsWithin] with ε hg hu hε
    rw [Real.dist_0_eq_abs, abs_of_nonneg (cnorm_nonneg _ _)]
    refine (cnorm_le (C := η / 2) fun α hα x => ?_).trans_lt (half_lt_self hη)
    rw [D, W_sub, hg.1, W_avg hs hz hε]
    have cs : HasCompactSupport (D α φ) :=
      φ.compact.of_isClosed_subset (isClosed_tsupport _) (W_support _ _)
    have hi : Integrable (D α φ) :=
      (D_smooth φ.smooth α).continuous.integrable_of_hasCompactSupport cs
    refine (avg_sub_le hs hz h1 hε (integrable_mul_scale hs hz hε hi x) (hu ⟨α, hα⟩ x)).trans ?_
    calc η / 2 / (M + 1) * M = η / 2 * (M / (M + 1)) := by ring
      _ ≤ η / 2 := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).2 (by linarith))

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Coord n E] in
lemma shrink_shrink {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : (shrink U (ε + η) : Set E) ⊆ shrink (shrink U ε) η := by
  intro x hx
  have key : ∀ z ∈ closedBall x η, z ∈ U → z ∈ shrink U ε := fun z hz hzU => ⟨hzU, fun y hy =>
    hx.2 (mem_closedBall.2 ((dist_triangle y z x).trans (add_le_add hy hz)))⟩
  have h1 : closedBall x η ⊆ (U : Set E) :=
    (closedBall_subset_closedBall (by linarith)).trans hx.2
  exact ⟨key x (mem_closedBall_self hη.le) hx.1, fun z hz => key z hz (h1 hz)⟩

lemma smooth_locInt (T : Distr U) (hs : ContDiff ℝ ∞ ρ) (hz : ∀ x, 1 ≤ ‖x‖ → ρ x = 0) {ε : ℝ}
    (hε : 0 < ε) : LocInt (shrink U ε) (smooth T ρ ε) :=
  locInt_of_continuousOn (average_smoothOn T (scale_small hs hz hε)).continuousOn

/-- Step 4. `(T_ε)_η(x) = T(∫ ρ_ε(z - ·) ρ_η(x - z) dz)`. -/
lemma twice (T : Distr U) (hs : ContDiff ℝ ∞ ρ) (hz : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    (hev : ∀ x, ρ (-x) = ρ x) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {x : E}
    (hx : x ∈ shrink U (ε + η)) :
    ∃ h : (fun y => ∫ z, scale ρ η (x - z) * scale ρ ε (y - z)) ∈ testSpace U,
      smooth (ofFun _ (smooth_locInt T hs hz hε)) ρ η x = T ⟨_, h⟩ := by
  obtain ⟨h, e⟩ := integral_smooth T hs hz hev hε
    ((scale_small hs hz hη).test (shrink_shrink hε hη hx))
  refine ⟨h, Eq.trans ?_ e⟩
  rw [smooth, average_eq _ (scale_small hs hz hη) (shrink_shrink hε hη hx)]
  rfl

/-- Part (d). `(T_ε)_η = (T_η)_ε` on `U_{ε+η}`. -/
theorem smooth_comm (T : Distr U) (hs : ContDiff ℝ ∞ ρ) (hz : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    (hev : ∀ x, ρ (-x) = ρ x) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {x : E}
    (hx : x ∈ shrink U (ε + η)) :
    smooth (ofFun _ (smooth_locInt T hs hz hε)) ρ η x =
      smooth (ofFun _ (smooth_locInt T hs hz hη)) ρ ε x := by
  obtain ⟨h1, e1⟩ := twice T hs hz hev hε hη hx
  obtain ⟨h2, e2⟩ := twice T hs hz hev hη hε (add_comm ε η ▸ hx)
  rw [e1, e2]
  congr 1
  ext y
  have ev (r : ℝ) (z : E) : scale ρ r (-z) = scale ρ r z := by
    rw [scale, scale, smul_neg, hev]
  -- The substitution `z ↦ x + y - z`.
  change ∫ z, scale ρ η (x - z) * scale ρ ε (y - z) = ∫ z, scale ρ ε (x - z) * scale ρ η (y - z)
  rw [← integral_sub_left_eq_self _ volume (x + y)]
  congr 1; ext z
  rw [show x - (x + y - z) = -(y - z) by abel, show y - (x + y - z) = -(x - z) by abel, ev, ev,
    mul_comm]

/-- `ana.distributions.smoothing.proof`. Let `ρ` be a test function on `ℝⁿ` with `∫ρ = 1`,
`ρ(-x) = ρ(x)` and `ρ(x) = 0` for `|x| ≥ 1`, and let `ρ_ε(x) = ε⁻ⁿ ρ(x/ε)`. For a distribution `T` on
`U` let `T_ε(x) = T(ρ_ε(x - ·))` for `x ∈ U_ε`.
(a) `T_ε` is smooth on the open set `U_ε`, and `∂^α T_ε = (∂^α T)_ε`.
(b) `∫ T_ε φ = T(φ * ρ_ε)` for `φ ∈ 𝒟(U_ε)`, where `(φ * ρ_ε)(y) = ∫ φ(x) ρ_ε(y - x) dx`.
(c) For each `φ ∈ 𝒟(U)` we have `φ ∈ 𝒟(U_ε)` for small `ε`, and `∫ T_ε φ → T(φ)` for `ε → 0`.
(d) `(T_ε)_η = (T_η)_ε` on `U_{ε+η}`, which lies in `(U_ε)_η` and in `(U_η)_ε`. -/
theorem smoothing (T : Distr U) (hs : ContDiff ℝ ∞ ρ) (hz : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    (hev : ∀ x, ρ (-x) = ρ x) (h1 : ∫ x, ρ x = 1) :
    (∀ ε > 0, ContDiffOn ℝ ∞ (smooth T ρ ε) (shrink U ε) ∧
      ∀ α : Fin n → ℕ, EqOn (D α (smooth T ρ ε)) (smooth (DD α T) ρ ε) (shrink U ε)) ∧
    (∀ ε > 0, ∀ φ : Test (shrink U ε),
      ∃ h : (fun y => ∫ x, φ x * scale ρ ε (y - x)) ∈ testSpace U,
        ∫ x in shrink U ε, smooth T ρ ε x * φ x = T ⟨_, h⟩) ∧
    (∀ φ : Test U, (∀ᶠ ε in 𝓝[>] (0 : ℝ), tsupport φ ⊆ (shrink U ε : Set E)) ∧
      Tendsto (fun ε => ∫ x in shrink U ε, smooth T ρ ε x * φ x) (𝓝[>] (0 : ℝ)) (𝓝 (T φ))) ∧
    ∀ (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η), ∀ x ∈ shrink U (ε + η),
      (x ∈ shrink (shrink U ε) η ∧ x ∈ shrink (shrink U η) ε) ∧
      smooth (ofFun _ (smooth_locInt T hs hz hε)) ρ η x =
        smooth (ofFun _ (smooth_locInt T hs hz hη)) ρ ε x :=
  ⟨fun _ hε => ⟨average_smoothOn T (scale_small hs hz hε), D_average T (scale_small hs hz hε)⟩,
    fun _ hε φ => integral_smooth T hs hz hev hε φ,
    fun φ => ⟨eventually_support φ, tendsto_smooth T hs hz hev h1 φ⟩,
    fun ε η hε hη _ hx => ⟨⟨shrink_shrink hε hη hx, shrink_shrink hη hε (add_comm ε η ▸ hx)⟩,
      smooth_comm T hs hz hev hε hη hx⟩⟩

end Arche.Lessons.Distributions.SmoothingLimits
