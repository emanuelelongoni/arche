import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

open Filter Topology Set Metric
namespace Arche.Lessons.ComplexDynamics.Koenigs

variable {f φ ψ h : ℂ → ℂ} {l : ℂ}

/-- A holomorphic function with a derivative different from `0` at `a` has a holomorphic inverse
near `f a`. -/
lemma inverse {a : ℂ} (hf : AnalyticAt ℂ f a) (hd : deriv f a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f a) ∧ g (f a) = a ∧ deriv g (f a) = (deriv f a)⁻¹ ∧
      (∀ᶠ z in 𝓝 a, g (f z) = z) ∧ ∀ᶠ w in 𝓝 (f a), f (g w) = w := by
  have s := hf.hasStrictDerivAt
  have left := s.eventually_left_inverse hd
  have right := s.eventually_right_inverse hd
  have an := hf.analyticAt_localInverse hd
  set g := s.localInverse f (deriv f a) a hd
  have ga : g (f a) = a := left.self_of_nhds
  refine ⟨g, an, ga, ?_, left, right⟩
  have c : HasDerivAt (fun w => f (g w)) (deriv f a * deriv g (f a)) (f a) := by
    have : HasDerivAt f (deriv f a) (g (f a)) := by rw [ga]; exact s.hasDerivAt
    exact this.comp _ an.differentiableAt.hasDerivAt
  exact eq_inv_of_mul_eq_one_right
    (c.unique ((hasDerivAt_id (f a)).congr_of_eventuallyEq right))

/-- What the theorem claims of the linear coordinate `φ`. -/
structure Linear (f : ℂ → ℂ) (l : ℂ) (φ : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ φ 0
  zero : φ 0 = 0
  one : deriv φ 0 = 1
  eq : ∀ᶠ z in 𝓝 0, φ (f z) = l * φ z

/-- Step 1. Near `0` the map contracts and differs from its linear part by `O(|z|²)`. -/
lemma local_bounds (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hl : deriv f 0 = l) {s : ℝ}
    (hs : ‖l‖ < s) : ∃ r > 0, ∃ C > 0, DifferentiableOn ℂ f (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ s * ‖z‖ ∧ ‖f z - l * z‖ ≤ C * ‖z‖ ^ 2 := by
  let u := dslope f 0
  have hu : AnalyticAt ℂ u 0 := hf.dslope 0
  have u0 : u 0 = l := by rw [← hl]; exact dslope_same f 0
  have fu (z : ℂ) : f z = z * u z := by
    have := sub_smul_dslope f 0 z
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  let v := dslope u 0
  have uv (z : ℂ) : u z - l = z * v z := by
    have := sub_smul_dslope u 0 z
    rw [u0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have e₁ : ∀ᶠ z in 𝓝 0, ‖u z‖ < s :=
    hu.continuousAt.norm.eventually_lt_const (show ‖u 0‖ < s by rwa [u0])
  have e₂ : ∀ᶠ z in 𝓝 0, ‖v z‖ < ‖v 0‖ + 1 :=
    (hu.dslope 0).continuousAt.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.mp
    (e₁.and (e₂.and hf.eventually_analyticAt))
  refine ⟨r, hr, ‖v 0‖ + 1, by positivity,
    fun z hz => (H z hz).2.2.differentiableAt.differentiableWithinAt, fun z hz => ⟨?_, ?_⟩⟩
  · rw [fu, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (H z hz).1.le (norm_nonneg z)
  · rw [fu, show z * u z - l * z = z * (u z - l) by ring, uv, ← mul_assoc, ← sq, norm_mul,
      norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (H z hz).2.1.le (by positivity)

/-- Step 1. The functions `l⁻ⁿ fⁿ` converge to a linear coordinate. -/
lemma attracting (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hl : deriv f 0 = l) (l0 : l ≠ 0)
    (l1 : ‖l‖ < 1) : ∃ φ, Linear f l φ := by
  have lp : 0 < ‖l‖ := norm_pos_iff.mpr l0
  obtain ⟨s, hs, hs'⟩ := exists_between (Real.lt_sqrt_of_sq_lt (show ‖l‖ ^ 2 < ‖l‖ by nlinarith))
  have s0 : 0 < s := lp.trans hs
  have ss : s ^ 2 < ‖l‖ := (Real.lt_sqrt s0.le).mp hs'
  have s1 : s < 1 := by nlinarith
  obtain ⟨r, hr, C, hC, df, bd⟩ := local_bounds hf h0 hl hs
  have maps : MapsTo f (ball 0 r) (ball 0 r) := by
    intro z hz
    have := (bd z hz).1
    rw [mem_ball_zero_iff] at *
    nlinarith [norm_nonneg z]
  have small (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : ‖f^[n] z‖ ≤ s ^ n * r := by
    induction n with
    | zero => simpa using (mem_ball_zero_iff.mp hz).le
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc _ ≤ s * ‖f^[n] z‖ := (bd _ (maps.iterate n hz)).1
        _ ≤ s * (s ^ n * r) := mul_le_mul_of_nonneg_left ih s0.le
        _ = _ := by ring
  let F : ℕ → ℂ → ℂ := fun n z => (l ^ n)⁻¹ * f^[n] z
  have dF (n : ℕ) : DifferentiableOn ℂ (F n) (ball 0 r) := by
    refine DifferentiableOn.const_mul ?_ _
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih => rw [Function.iterate_succ']; exact df.comp ih (maps.iterate n)
  have step (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      ‖F (n + 1) z - F n z‖ ≤ C * r ^ 2 / ‖l‖ * (s ^ 2 / ‖l‖) ^ n := by
    have e : F (n + 1) z - F n z = (l ^ (n + 1))⁻¹ * (f (f^[n] z) - l * f^[n] z) := by
      simp only [F, Function.iterate_succ_apply']
      field_simp
      ring
    rw [e, norm_mul, norm_inv, norm_pow]
    calc _ ≤ (‖l‖ ^ (n + 1))⁻¹ * (C * (s ^ n * r) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((bd _ (maps.iterate n hz)).2.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (small n z hz) 2) hC.le
      _ = _ := by rw [div_pow]; field_simp; ring
  have sm : Summable fun n : ℕ => C * r ^ 2 / ‖l‖ * (s ^ 2 / ‖l‖) ^ n :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one lp).mpr ss)).mul_left _
  let φ : ℂ → ℂ := fun z => (∑' n, (F (n + 1) z - F n z)) + z
  have lim : TendstoUniformlyOn F φ atTop (ball 0 r) := by
    have t := tendstoUniformlyOn_tsum_nat sm step
    rw [Metric.tendstoUniformlyOn_iff] at t ⊢
    intro ε hε
    filter_upwards [t ε hε] with n hn z hz
    have := hn z hz
    rw [Finset.sum_range_sub (fun n => F n z), show F 0 z = z by simp [F]] at this
    rw [dist_eq_norm] at this ⊢
    rwa [show φ z - F n z = (∑' n, (F (n + 1) z - F n z)) - (F n z - z) by simp only [φ]; ring]
  have loc := lim.tendstoLocallyUniformlyOn
  have dF' := Eventually.of_forall (f := atTop) dF
  have dφ : DifferentiableOn ℂ φ (ball 0 r) := loc.differentiableOn dF' isOpen_ball
  have m0 := mem_ball_self (x := (0 : ℂ)) hr
  have pt (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : Tendsto (fun n => F n z) atTop (𝓝 (φ z)) :=
    lim.tendsto_at hz
  have fix (n : ℕ) : f^[n] 0 = 0 := Function.iterate_fixed h0 n
  refine ⟨φ, dφ.analyticAt (ball_mem_nhds 0 hr), ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (pt 0 m0) (tendsto_const_nhds.congr fun n => ?_)
    simp only [F, fix, mul_zero]
  · refine tendsto_nhds_unique ((loc.deriv dF' isOpen_ball).tendsto_at m0)
      (tendsto_const_nhds.congr fun n => ?_)
    have d : HasDerivAt f l 0 := hl ▸ hf.differentiableAt.hasDerivAt
    exact (((HasDerivAt.iterate 0 d h0 n).const_mul (l ^ n)⁻¹).deriv.trans
      (inv_mul_cancel₀ (pow_ne_zero n l0))).symm
  · filter_upwards [ball_mem_nhds 0 hr] with z hz
    refine tendsto_nhds_unique (pt _ (maps hz))
      (((pt z hz).comp (tendsto_add_atTop_nat 1)).const_mul l |>.congr fun n => ?_)
    simp only [F, Function.comp_apply, Function.iterate_succ_apply]
    field_simp
    ring

/-- Step 2. A repelling fixed point is an attracting one of the inverse. -/
lemma repelling (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hl : deriv f 0 = l) (l1 : 1 < ‖l‖) :
    ∃ φ, Linear f l φ := by
  have l0 : l ≠ 0 := norm_pos_iff.mp (one_pos.trans l1)
  obtain ⟨g, ag, g0, dg, left, _⟩ := inverse hf (by rwa [hl])
  rw [h0] at ag g0 dg
  rw [hl] at dg
  obtain ⟨φ, a, z, o, e⟩ := attracting ag g0 dg (inv_ne_zero l0)
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ l1)
  refine ⟨φ, a, z, o, ?_⟩
  have t : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [h0] using hf.continuousAt.tendsto
  filter_upwards [left, t.eventually e] with z hz hw
  rw [hz] at hw
  rw [hw, mul_inv_cancel_left₀ l0]

/-- Step 3. A function that commutes with the multiplication by `l` is the identity, if its
derivative is `1`. The coefficients are compared at the lowest term of `h(w) - w`. -/
lemma rigid (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) (h1 : deriv h 0 = 1) (l0 : l ≠ 0)
    (l1 : ‖l‖ ≠ 1) (e : ∀ᶠ w in 𝓝 0, h (l * w) = l * h w) : ∀ᶠ w in 𝓝 0, h w = w := by
  by_contra no
  let u : ℂ → ℂ := fun w => h w - w
  have hu : AnalyticAt ℂ u 0 := hh.sub analyticAt_id
  obtain ⟨k, v, av, v0, uv⟩ := hu.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    fun z => no (z.mono fun _ h => sub_eq_zero.mp h)
  simp only [sub_zero, smul_eq_mul] at uv
  have t : Tendsto (fun w => l * w) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul l).tendsto 0
  have k0 : k ≠ 0 := by
    rintro rfl
    have := uv.self_of_nhds
    rw [pow_zero, one_mul] at this
    exact v0 (by rw [← this]; simp only [u, h0, sub_zero])
  have k1 : k ≠ 1 := by
    rintro rfl
    have d₁ : HasDerivAt u (1 - 1) 0 :=
      (h1 ▸ hh.differentiableAt.hasDerivAt).sub (hasDerivAt_id 0)
    have d₂ := ((hasDerivAt_id (0 : ℂ)).mul av.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (f₁ := u) (uv.mono fun w hw => by rw [hw, pow_one]; rfl)
    have := d₁.unique d₂
    simp only [sub_self, one_mul, id, zero_mul, add_zero] at this
    exact v0 this.symm
  have near : ∀ᶠ w in 𝓝[≠] 0, l ^ k * v (l * w) = l * v w := by
    filter_upwards [nhdsWithin_le_nhds uv, nhdsWithin_le_nhds (t.eventually uv),
      nhdsWithin_le_nhds e, self_mem_nhdsWithin] with w a b c hw
    have hw : w ≠ 0 := hw
    have : u (l * w) = l * u w := by simp only [u, c]; ring
    rw [a, b, mul_pow] at this
    refine mul_left_cancel₀ (pow_ne_zero k hw) ?_
    linear_combination this
  have c₁ : Tendsto (fun w => l ^ k * v (l * w)) (𝓝[≠] 0) (𝓝 (l ^ k * v 0)) :=
    ((av.continuousAt.tendsto.comp t).const_mul _).mono_left nhdsWithin_le_nhds
  have c₂ : Tendsto (fun w => l * v w) (𝓝[≠] 0) (𝓝 (l * v 0)) :=
    (av.continuousAt.tendsto.const_mul _).mono_left nhdsWithin_le_nhds
  have eq := mul_right_cancel₀ v0 (tendsto_nhds_unique (c₁.congr' near) c₂)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : ‖l‖ ^ j = 1 := by
    rw [← norm_pow, mul_right_cancel₀ l0 (show l ^ j * l = 1 * l by rw [← pow_succ, eq, one_mul]),
      norm_one]
  exact l1 ((pow_eq_one_iff_of_nonneg (norm_nonneg l) (by omega)).mp this)

/-- Step 3. Two linear coordinates agree near `0`. -/
lemma unique (l0 : l ≠ 0) (l1 : ‖l‖ ≠ 1) (hf : ContinuousAt f 0) (h0 : f 0 = 0)
    (a : Linear f l φ) (b : Linear f l ψ) : ∀ᶠ z in 𝓝 0, φ z = ψ z := by
  obtain ⟨g, ag, g0, dg, left, right⟩ := inverse a.analytic (by rw [a.one]; exact one_ne_zero)
  rw [a.zero] at ag g0 dg right
  have tg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [g0] using ag.continuousAt.tendsto
  have tf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [h0] using hf.tendsto
  have tφ : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [a.zero] using a.analytic.continuousAt.tendsto
  have hb : AnalyticAt ℂ ψ (g 0) := by rw [g0]; exact b.analytic
  have H : ∀ᶠ w in 𝓝 0, ψ (g w) = w := by
    refine rigid (l := l) (h := fun w => ψ (g w)) (hb.comp ag) (by rw [g0, b.zero]) ?_ l0 l1 ?_
    · have : HasDerivAt ψ 1 (g 0) := by
        rw [g0, ← b.one]; exact b.analytic.differentiableAt.hasDerivAt
      have := (this.comp 0 ag.differentiableAt.hasDerivAt).deriv
      rw [dg, a.one, inv_one, mul_one] at this
      exact this
    · filter_upwards [right, tg.eventually a.eq, tg.eventually b.eq,
        (tf.comp tg).eventually left] with w r p q s
      rw [← q]
      congr 1
      rw [Function.comp_apply, p, r] at s
      exact s
  filter_upwards [left, tφ.eventually H] with z hz hw
  rw [← hw, hz]

/-- ana.complex-dynamics.koenigs.proof. A linear coordinate exists, and it is unique near `0`. -/
theorem koenigs (f : ℂ → ℂ) (l : ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hl : deriv f 0 = l) (l0 : l ≠ 0) (l1 : ‖l‖ ≠ 1) :
    (∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 = 1 ∧
      ∀ᶠ z in 𝓝 0, φ (f z) = l * φ z) ∧
    ∀ φ ψ : ℂ → ℂ,
      (AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 = 1 ∧ ∀ᶠ z in 𝓝 0, φ (f z) = l * φ z) →
      (AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 = 1 ∧ ∀ᶠ z in 𝓝 0, ψ (f z) = l * ψ z) →
      ∀ᶠ z in 𝓝 0, φ z = ψ z := by
  constructor
  · obtain ⟨φ, a, b, c, d⟩ : ∃ φ, Linear f l φ := by
      rcases lt_or_gt_of_ne l1 with h | h
      · exact attracting hf h0 hl l0 h
      · exact repelling hf h0 hl h
    exact ⟨φ, a, b, c, d⟩
  · rintro φ ψ ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    exact unique l0 l1 hf.continuousAt h0 ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩

end Arche.Lessons.ComplexDynamics.Koenigs
