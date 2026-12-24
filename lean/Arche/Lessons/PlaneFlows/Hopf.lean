import Arche.Lessons.PlaneFlows.SharedB
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Periodic

namespace Arche.Lessons.PlaneFlows.Hopf
open Set Filter Topology Metric Complex
noncomputable section

/-- The field `z' = (μ + iβ) z + (a + ib) |z|² z`. -/
def field (μ β a b : ℝ) (z : ℂ) : ℂ := (μ + β * I) * z + (a + b * I) * ((‖z‖ ^ 2 : ℝ) : ℂ) * z

variable {μ β a b : ℝ}

lemma smooth : ContDiffOn ℝ 1 (field μ β a b) univ := by
  have : ContDiff ℝ 1 fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
  exact ((contDiff_const.mul contDiff_id).add ((contDiff_const.mul this).mul
    contDiff_id)).contDiffOn

lemma field_zero : field μ β a b 0 = 0 := by simp [field]

/-- A solution that does not start at `0` is never `0`. -/
lemma ne_zero {z : ℝ → ℂ} {J : Set ℝ} (hz : IsSol (field μ β a b) univ z J) (hJ : Convex ℝ J)
    (h0 : (0:ℝ) ∈ J) (z0 : z 0 ≠ 0) {t : ℝ} (ht : t ∈ J) : z t ≠ 0 := by
  intro e
  have c : IsSol (field μ β a b) univ (fun _ => 0) J := fun t _ =>
    ⟨trivial, by rw [field_zero]; exact hasDerivWithinAt_const _ _ _⟩
  exact z0 (hz.eqOn isOpen_univ smooth c hJ.isPreconnected ht e h0)

/-- The inverse of the squared distance. -/
def q (z : ℝ → ℂ) (t : ℝ) : ℝ := (‖z t‖ ^ 2)⁻¹

/-- Step 1, the linear equation for `q`. -/
lemma q_deriv {z : ℝ → ℂ} {J : Set ℝ} (hz : IsSol (field μ β a b) univ z J) {t : ℝ} (ht : t ∈ J)
    (zt : z t ≠ 0) : HasDerivWithinAt (q z) (-2 * μ * q z t - 2 * a) J t := by
  have n : ‖z t‖ ≠ 0 := norm_ne_zero_iff.2 zt
  have ds : HasDerivWithinAt (fun t => ‖z t‖ ^ 2) (2 * μ * ‖z t‖ ^ 2 + 2 * a * (‖z t‖ ^ 2) ^ 2)
      J t := by
    refine (hz t ht).2.norm_sq.congr_deriv ?_
    have e : ‖z t‖ ^ 2 = (z t).re * (z t).re + (z t).im * (z t).im := by
      rw [← normSq_eq_norm_sq, normSq_apply]
    rw [Complex.inner, field, e]
    simp
    ring
  refine (ds.inv (by positivity)).congr_deriv ?_
  simp only [q]
  field_simp
  ring

/-- Step 1, the solution of this equation. -/
lemma step1 {z : ℝ → ℂ} {J : Set ℝ} (hz : IsSol (field μ β a b) univ z J) (hJ : Convex ℝ J)
    (h0 : (0:ℝ) ∈ J) (z0 : z 0 ≠ 0) :
    ∀ t ∈ J, (μ ≠ 0 → q z t = (q z 0 + a / μ) * Real.exp (-2 * μ * t) - a / μ) ∧
      (μ = 0 → q z t = q z 0 - 2 * a * t) := by
  have dq (t) (ht : t ∈ J) := q_deriv hz ht (ne_zero hz hJ h0 z0 ht)
  intro t ht
  constructor
  · intro m0
    have d (t) (ht : t ∈ J) : HasDerivWithinAt
        (fun t => (q z t + a / μ) * Real.exp (2 * μ * t)) 0 J t := by
      refine (((dq t ht).add_const _).mul
        (((hasDerivWithinAt_id t J).const_mul (2 * μ)).exp)).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    have := const_of_deriv_zero hJ d h0 ht
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← Real.exp_add]
    simp
  · intro m0
    have d (t) (ht : t ∈ J) : HasDerivWithinAt (fun t => q z t + 2 * a * t) 0 J t := by
      refine ((dq t ht).add ((hasDerivWithinAt_id t J).const_mul (2 * a))).congr_deriv ?_
      rw [m0]; ring
    have := const_of_deriv_zero hJ d h0 ht
    simp only [mul_zero, add_zero] at this
    linarith

lemma q_pos {z : ℝ → ℂ} {t : ℝ} (h : z t ≠ 0) : 0 < q z t := by
  have := norm_pos_iff.2 h
  simp only [q]; positivity

lemma norm_eq {z : ℝ → ℂ} {t : ℝ} : ‖z t‖ = √((q z t)⁻¹) := by
  simp [q]

/-- Step 2, the bound. -/
lemma bound_a (ha : a < 0) (hm : μ ≤ 0) {z : ℝ → ℂ} {J : Set ℝ}
    (hz : IsSol (field μ β a b) univ z J) (hJ : Convex ℝ J) (J0 : J ⊆ Ici 0) (h0 : (0:ℝ) ∈ J)
    {t : ℝ} (ht : t ∈ J) : ‖z t‖ ≤ ‖z 0‖ := by
  by_cases z0 : z 0 = 0
  · have c : IsSol (field μ β a b) univ (fun _ => 0) J := fun t _ =>
      ⟨trivial, by rw [field_zero]; exact hasDerivWithinAt_const _ _ _⟩
    have := hz.eqOn isOpen_univ smooth c hJ.isPreconnected h0 z0 ht
    rw [this]; simp
  have t0 : 0 ≤ t := J0 ht
  have zt := ne_zero hz hJ h0 z0 ht
  obtain ⟨s1, s2⟩ := step1 hz hJ h0 z0 t ht
  have p := q_pos z0
  have le : q z 0 ≤ q z t := by
    rcases hm.eq_or_lt with m0 | m0
    · rw [s2 m0]; nlinarith
    · rw [s1 m0.ne]
      have : 0 < a / μ := div_pos_of_neg_of_neg ha m0
      have : 1 ≤ Real.exp (-2 * μ * t) := Real.one_le_exp (by nlinarith)
      nlinarith
  rw [norm_eq, norm_eq (z := z) (t := 0)]
  exact Real.sqrt_le_sqrt (inv_anti₀ p le)

/-- Step 2. Part (a). -/
lemma step2 (ha : a < 0) (hm : μ ≤ 0) :
    (∀ w, ∃ z, IsSol (field μ β a b) univ z (Ici 0) ∧ z 0 = w) ∧
    (∀ z, IsSol (field μ β a b) univ z (Ici 0) → Tendsto z atTop (𝓝 0)) ∧
    AsympStable (field μ β a b) univ 0 := by
  have ex (w : ℂ) : ∃ z, IsSol (field μ β a b) univ z (Ici 0) ∧ z 0 = w ∧
      ∀ t, 0 ≤ t → ‖z t‖ ≤ ‖w‖ := by
    obtain ⟨z, hz, z0, h⟩ := exists_forward isOpen_univ (smooth (μ := μ) (β := β) (a := a) (b := b))
      (isCompact_closedBall 0 ‖w‖) (subset_univ _) (y := w) (by simp) fun T hT x hx x0 t ht => by
        simpa [x0] using bound_a ha hm hx (convex_Icc 0 T) (fun t ht => ht.1) ⟨le_rfl, hT⟩ ht
    exact ⟨z, hz, z0, fun t ht => by simpa using h t ht⟩
  have lim (z) (hz : IsSol (field μ β a b) univ z (Ici 0)) : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    by_cases z0 : z 0 = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := bound_a ha hm hz (convex_Ici 0) Subset.rfl self_mem_Ici ht
      rw [z0, norm_zero] at this
      exact (le_antisymm this (norm_nonneg _)).symm
    have hq : Tendsto (q z) atTop atTop := by
      rcases hm.eq_or_lt with m0 | m0
      · have : Tendsto (fun t => q z 0 + (-2 * a) * t) atTop atTop :=
          tendsto_atTop_add_const_left _ _
            ((tendsto_const_mul_atTop_of_pos (by linarith)).2 tendsto_id)
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        rw [(step1 hz (convex_Ici 0) self_mem_Ici z0 t ht).2 m0]; ring
      · have c : 0 < q z 0 + a / μ := add_pos (q_pos z0) (div_pos_of_neg_of_neg ha m0)
        have : Tendsto (fun t => (q z 0 + a / μ) * Real.exp (-2 * μ * t) - a / μ) atTop atTop := by
          refine tendsto_atTop_add_const_right _ _ ((tendsto_const_mul_atTop_of_pos c).2
            (Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (by linarith)).2
              tendsto_id)))
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        rw [(step1 hz (convex_Ici 0) self_mem_Ici z0 t ht).1 m0.ne]
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp hq)
    rw [Real.sqrt_zero] at this
    exact this.congr fun t => norm_eq.symm
  refine ⟨fun w => (ex w).imp fun z h => ⟨h.1, h.2.1⟩, lim,
    ⟨⟨trivial, field_zero⟩, fun ε e0 => ⟨ε, e0, fun w _ hw => ?_⟩⟩, 1, one_pos,
    fun z hz _ => lim z hz⟩
  obtain ⟨z, hz, z0, h⟩ := ex w
  exact ⟨z, hz, z0, fun t ht => by
    rw [sub_zero] at hw ⊢; exact (h t ht).trans_lt hw⟩

/-- The radius of the circle. -/
def rad (μ a : ℝ) : ℝ := √(μ / -a)

lemma rad_pos (ha : a < 0) (hm : 0 < μ) : 0 < rad μ a :=
  Real.sqrt_pos.2 (div_pos hm (neg_pos.2 ha))

lemma rad_sq (ha : a < 0) (hm : 0 < μ) : rad μ a ^ 2 = μ / -a :=
  Real.sq_sqrt (div_pos hm (neg_pos.2 ha)).le

/-- Step 3. For `μ > 0` the solutions exist and approach the circle, and `0` is unstable. -/
lemma step3 (ha : a < 0) (hm : 0 < μ) :
    (∀ w, w ≠ 0 → ∃ z, IsSol (field μ β a b) univ z (Ici 0) ∧ z 0 = w) ∧
    (∀ z, IsSol (field μ β a b) univ z (Ici 0) → z 0 ≠ 0 →
      Tendsto (fun t => ‖z t‖) atTop (𝓝 (rad μ a))) ∧
    ¬Stable (field μ β a b) univ 0 := by
  have k0 : 0 < -(a / μ) := by rw [← neg_div]; exact div_pos (neg_pos.2 ha) hm
  have ex (w : ℂ) (w0 : w ≠ 0) : ∃ z, IsSol (field μ β a b) univ z (Ici 0) ∧ z 0 = w := by
    have wp : 0 < (‖w‖ ^ 2)⁻¹ := by have := norm_pos_iff.2 w0; positivity
    let k := min (‖w‖ ^ 2)⁻¹ (-(a / μ))
    have kp : 0 < k := lt_min wp k0
    obtain ⟨z, hz, z0, -⟩ := exists_forward isOpen_univ
      (smooth (μ := μ) (β := β) (a := a) (b := b))
      (isCompact_closedBall 0 √(k⁻¹)) (subset_univ _) (y := w) (by
        rw [mem_closedBall_zero_iff]
        refine Real.le_sqrt_of_sq_le ?_
        rw [← inv_inv (‖w‖ ^ 2)]
        exact inv_anti₀ kp (min_le_left _ _)) fun T hT x hx x0 t ht => by
        have s := (step1 hx (convex_Icc 0 T) ⟨le_rfl, hT⟩ (x0 ▸ w0) t ht).1 hm.ne'
        rw [mem_closedBall_zero_iff, norm_eq]
        refine Real.sqrt_le_sqrt (inv_anti₀ kp ?_)
        have e0 : q x 0 = (‖w‖ ^ 2)⁻¹ := by rw [q, x0]
        have e1 : Real.exp (-2 * μ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
        have e2 := Real.exp_pos (-2 * μ * t)
        rw [s, e0]
        have m1 : k ≤ (‖w‖ ^ 2)⁻¹ := min_le_left _ _
        have m2 : k ≤ -(a / μ) := min_le_right _ _
        nlinarith
    exact ⟨z, hz, z0⟩
  have lim (z) (hz : IsSol (field μ β a b) univ z (Ici 0)) (z0 : z 0 ≠ 0) :
      Tendsto (fun t => ‖z t‖) atTop (𝓝 (rad μ a)) := by
    have hq : Tendsto (q z) atTop (𝓝 (-(a / μ))) := by
      have e : Tendsto (fun t => Real.exp (-2 * μ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith)).2 tendsto_id)
      have := (e.const_mul (q z 0 + a / μ)).sub_const (a / μ)
      rw [mul_zero, zero_sub] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [(step1 hz (convex_Ici 0) self_mem_Ici z0 t ht).1 hm.ne']
    have := (Real.continuous_sqrt.tendsto _).comp (hq.inv₀ k0.ne')
    rw [show (-(a / μ))⁻¹ = μ / -a by rw [← div_neg, inv_div, neg_div, div_neg]] at this
    exact this.congr fun t => norm_eq.symm
  refine ⟨ex, lim, fun ⟨_, st⟩ => ?_⟩
  have r0 := rad_pos ha hm
  obtain ⟨δ, d0, hδ⟩ := st (rad μ a / 2) (by linarith)
  have n : ‖((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨z, hz, z0, h⟩ := hδ ((δ / 2 : ℝ) : ℂ) trivial (by rw [sub_zero, n]; linarith)
  have l := lim z hz (by rw [z0, ← norm_ne_zero_iff, n]; positivity)
  have := le_of_tendsto l (b := rad μ a / 2) (by
    filter_upwards [eventually_ge_atTop 0] with t ht
    simpa using (h t ht).le)
  linarith

/-- The speed on the circle. -/
def speed (μ β a b : ℝ) : ℝ := β + b * rad μ a ^ 2

/-- Step 4, the equation on the circle. -/
lemma on_circle (ha : a < 0) (hm : 0 < μ) {w : ℂ} (hw : ‖w‖ = rad μ a) :
    field μ β a b w = (speed μ β a b * I) * w := by
  have : μ + a * rad μ a ^ 2 = 0 := by 
    rw [rad_sq ha hm]; have := ha.ne; field_simp; ring
  have c : (μ : ℂ) + a * (rad μ a : ℂ) ^ 2 = 0 := by exact_mod_cast this
  rw [field, hw, speed]
  push_cast
  linear_combination w * c

lemma circle_solution (ha : a < 0) (hm : 0 < μ) {w : ℂ} (hw : ‖w‖ = rad μ a) :
    IsSol (field μ β a b) univ (fun t => w * exp ((speed μ β a b * t : ℝ) * I)) univ := by
  intro t _
  refine ⟨trivial, HasDerivAt.hasDerivWithinAt ?_⟩
  rw [on_circle ha hm (by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, hw])]
  have := (((hasDerivAt_id t).const_mul (speed μ β a b)).ofReal_comp.mul_const I).cexp.const_mul w
  refine this.congr_deriv ?_
  simp only [id, mul_one]; ring

lemma circle_unique (ha : a < 0) (hm : 0 < μ) {z : ℝ → ℂ}
    (hz : IsSol (field μ β a b) univ z univ) (h0 : ‖z 0‖ = rad μ a) :
    z = fun t => z 0 * exp ((speed μ β a b * t : ℝ) * I) := by
  ext1 t
  exact hz.eqOn isOpen_univ smooth (circle_solution ha hm h0) isPreconnected_univ (mem_univ 0)
    (by simp) (mem_univ t)

lemma period_circle {w : ℂ} (w0 : w ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    IsPeriod (fun t : ℝ => w * exp ((ω * t : ℝ) * I)) (2 * Real.pi / |ω|) := by
  have a0 : 0 < |ω| := abs_pos.2 hω
  refine ⟨by positivity, fun t => ?_, fun P P0 hP => ?_⟩
  · simp only []
    congr 1
    rw [exp_eq_exp_iff_exists_int]
    rcases lt_or_gt_of_ne hω with h | h
    · refine ⟨-1, ?_⟩
      rw [abs_of_neg h]; push_cast
      have : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
      field_simp
    · refine ⟨1, ?_⟩
      rw [abs_of_pos h]; push_cast
      have : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
      field_simp
  · have e := mul_left_cancel₀ w0 (hP 0)
    rw [exp_eq_exp_iff_exists_int] at e
    obtain ⟨n, hn⟩ := e
    have im := congrArg Complex.im hn
    simp at im
    have n0 : n ≠ 0 := by
      rintro rfl
      simp at im
      rcases im with h | h
      · exact hω h
      · exact P0.ne' h
    have : |ω| * P = |(n:ℝ)| * (2 * Real.pi) := by
      rw [← abs_of_pos P0, ← abs_mul, im, abs_mul, abs_of_pos Real.two_pi_pos]
    have one : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs n0
    rw [div_le_iff₀ a0]
    nlinarith [Real.pi_pos]

/-- Step 4. The closed orbits. -/
lemma step4 (ha : a < 0) (hm : 0 < μ) :
    (speed μ β a b ≠ 0 → (∀ γ, ClosedOrbit (field μ β a b) univ γ ↔ γ = sphere 0 (rad μ a)) ∧
      ∀ z, IsSol (field μ β a b) univ z univ → ‖z 0‖ = rad μ a →
        range z = sphere 0 (rad μ a) ∧ IsPeriod z (2 * Real.pi / |speed μ β a b|)) ∧
    (speed μ β a b = 0 → ∀ w ∈ sphere (0:ℂ) (rad μ a), Equilibrium (field μ β a b) univ w) := by
  have r0 := rad_pos ha hm
  refine ⟨fun hω => ?_, fun hω w hw => ⟨trivial, by
    rw [on_circle ha hm (mem_sphere_zero_iff_norm.1 hw), hω]; simp⟩⟩
  have ran (z) (hz : IsSol (field μ β a b) univ z univ) (z0 : ‖z 0‖ = rad μ a) :
      range z = sphere 0 (rad μ a) := by
    have e := circle_unique ha hm hz z0
    have n0 : z 0 ≠ 0 := norm_ne_zero_iff.1 (z0 ▸ r0.ne')
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨t, rfl⟩
      rw [mem_sphere_zero_iff_norm, e]
      simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, z0]
    · have hw := mem_sphere_zero_iff_norm.1 hw
      refine ⟨(w / z 0).arg / speed μ β a b, ?_⟩
      rw [congrFun e]
      simp only [mul_div_cancel₀ _ hω]
      have n : ‖w / z 0‖ = 1 := by rw [norm_div, hw, z0, div_self r0.ne']
      have := norm_mul_exp_arg_mul_I (w / z 0)
      rw [n, ofReal_one, one_mul] at this
      rw [this, mul_div_cancel₀ _ n0]
  have per (z) (hz : IsSol (field μ β a b) univ z univ) (z0 : ‖z 0‖ = rad μ a) :
      IsPeriod z (2 * Real.pi / |speed μ β a b|) := by
    rw [circle_unique ha hm hz z0]
    exact period_circle (norm_ne_zero_iff.1 (z0 ▸ r0.ne')) hω
  refine ⟨fun γ => ⟨?_, ?_⟩, fun z hz z0 => ⟨ran z hz z0, per z hz z0⟩⟩
  · rintro ⟨x, hx, ⟨P, P0, hP⟩, ⟨s, t, hst⟩, rfl⟩
    have x0 : x 0 ≠ 0 := fun h => by
      have c : IsSol (field μ β a b) univ (fun _ => 0) univ := fun t _ =>
        ⟨trivial, by rw [field_zero]; exact hasDerivWithinAt_const _ _ _⟩
      have := fun t => hx.eqOn isOpen_univ smooth c isPreconnected_univ (mem_univ 0) h (mem_univ t)
      exact hst ((this s).trans (this t).symm)
    apply ran x hx
    have s := (step1 hx convex_univ (mem_univ 0) x0 P (mem_univ P)).1 hm.ne'
    have qP : q x P = q x 0 := by simp only [q]; rw [← hP 0, zero_add]
    have lt : Real.exp (-2 * μ * P) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have z : (q x 0 + a / μ) * (1 - Real.exp (-2 * μ * P)) = 0 := by rw [qP] at s; linarith
    have v := (mul_eq_zero.1 z).resolve_right (by linarith)
    rw [norm_eq, rad, show q x 0 = -(a / μ) by linarith, ← div_neg, inv_div, neg_div, div_neg]
  · rintro rfl
    have hw : ‖((rad μ a : ℝ) : ℂ)‖ = rad μ a := by rw [norm_real, Real.norm_of_nonneg r0.le]
    have hx := circle_solution (β := β) (b := b) ha hm hw
    have x0 : ‖(rad μ a : ℂ) * exp ((speed μ β a b * (0:ℝ) : ℝ) * I)‖ = rad μ a := by simpa using hw
    have R := ran _ hx x0
    have p := per _ hx x0
    refine ⟨_, hx, ⟨_, p.1, p.2.1⟩, ?_, R.symm⟩
    by_contra! c
    have m1 : (rad μ a : ℂ) ∈ sphere (0:ℂ) (rad μ a) := by simpa using hw
    have m2 : -(rad μ a : ℂ) ∈ sphere (0:ℂ) (rad μ a) := by simpa using hw
    rw [← R] at m1 m2
    obtain ⟨s, hs⟩ := m1
    obtain ⟨t, ht⟩ := m2
    have := hs.symm.trans ((c s t).trans ht)
    have := congrArg Complex.re this
    simp at this
    linarith

/-- The remark for `a > 0`: reversing the time changes the sign of all parameters. -/
lemma reversed (ha : 0 < a) (hm : μ < 0) {z : ℝ → ℂ}
    (hz : IsSol (field μ β a b) univ z (Iic 0)) (z0 : z 0 ≠ 0) :
    Tendsto (fun t => ‖z t‖) atBot (𝓝 √(μ / -a)) := by
  have e : (fun y => -field μ β a b y) = field (-μ) (-β) (-a) (-b) := by
    ext1 y; simp only [field]; push_cast; ring
  have r := hz.reverse (J := Ici 0) fun t (ht : 0 ≤ t) => (neg_nonpos.2 ht : -t ≤ 0)
  rw [e] at r
  have := (step3 (β := -β) (b := -b) (neg_neg_of_pos ha) (neg_pos.2 hm)).2.1 _ r (by simpa using z0)
  rw [rad, show -μ / - -a = μ / -a by rw [neg_neg, neg_div, div_neg]] at this
  simpa [Function.comp_def] using this.comp tendsto_neg_atBot_atTop

/-- ana.plane-flows.hopf.proof. All claims of the theorem on the normal form, and the remark on `a > 0`. -/
theorem hopf (μ β a b : ℝ) :
    (a < 0 →
    (μ ≤ 0 →
      (∀ w, ∃ z, IsSol (field μ β a b) univ z (Ici 0) ∧ z 0 = w) ∧
      (∀ z, IsSol (field μ β a b) univ z (Ici 0) → Tendsto z atTop (𝓝 0)) ∧
      AsympStable (field μ β a b) univ 0) ∧
    (0 < μ →
      ¬Stable (field μ β a b) univ 0 ∧
      (∀ w, w ≠ 0 → ∃ z, IsSol (field μ β a b) univ z (Ici 0) ∧ z 0 = w) ∧
      (∀ z, IsSol (field μ β a b) univ z (Ici 0) → z 0 ≠ 0 →
        Tendsto (fun t => ‖z t‖) atTop (𝓝 √(μ / -a))) ∧
      (β + b * √(μ / -a) ^ 2 ≠ 0 →
        (∀ γ, ClosedOrbit (field μ β a b) univ γ ↔ γ = sphere 0 √(μ / -a)) ∧
        ∀ z, IsSol (field μ β a b) univ z univ → ‖z 0‖ = √(μ / -a) →
          range z = sphere 0 √(μ / -a) ∧
          IsPeriod z (2 * Real.pi / |β + b * √(μ / -a) ^ 2|)) ∧
      (β + b * √(μ / -a) ^ 2 = 0 →
        ∀ w ∈ sphere (0:ℂ) √(μ / -a), Equilibrium (field μ β a b) univ w))) ∧
    (0 < a → μ < 0 → ∀ z, IsSol (field μ β a b) univ z (Iic 0) → z 0 ≠ 0 →
      Tendsto (fun t => ‖z t‖) atBot (𝓝 √(μ / -a))) :=
  ⟨fun ha => ⟨step2 ha, fun hm => ⟨(step3 ha hm).2.2, (step3 ha hm).1, (step3 ha hm).2.1,
    step4 ha hm⟩⟩, fun ha hm _ hz z0 => reversed ha hm hz z0⟩
end
end Arche.Lessons.PlaneFlows.Hopf
