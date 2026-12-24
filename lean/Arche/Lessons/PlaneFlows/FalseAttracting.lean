import Arche.Lessons.PlaneFlows.SharedB
import Mathlib.Analysis.Complex.Trigonometric

namespace Arche.Lessons.PlaneFlows.FalseAttracting
open Set Filter Topology Metric Complex
noncomputable section

/-- The field in the plane without `0`, written with `r = |z|`, `x = Re z`. -/
def field (z : ℂ) : ℂ :=
  ((1 - ‖z‖ : ℝ) : ℂ) * z + ((1 - z.re / ‖z‖ : ℝ) : ℂ) * (I * z)

/-- The field in the coordinates `x, y`. -/
lemma field_coord (x y : ℝ) : field ⟨x, y⟩ =
    ⟨(1 - √(x ^ 2 + y ^ 2)) * x - (1 - x / √(x ^ 2 + y ^ 2)) * y,
      (1 - √(x ^ 2 + y ^ 2)) * y + (1 - x / √(x ^ 2 + y ^ 2)) * x⟩ := by
  have : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, normSq_mk, sq, sq]
  apply Complex.ext <;> simp [field, this]; ring

lemma smooth : ContDiffOn ℝ 1 field {0}ᶜ := by
  intro z hz
  have n : ContDiffAt ℝ 1 (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz
  have re : ContDiffAt ℝ 1 (fun z : ℂ => z.re) z := reCLM.contDiff.contDiffAt
  have c {g : ℂ → ℝ} (hg : ContDiffAt ℝ 1 g z) : ContDiffAt ℝ 1 (fun z => (g z : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z hg
  exact (((c (contDiffAt_const.sub n)).mul contDiffAt_id).add
    ((c (contDiffAt_const.sub (re.div n (norm_ne_zero_iff.2 hz)))).mul
      (contDiffAt_const.mul contDiffAt_id))).contDiffWithinAt

/-- A solution of the equation for the angle, for all times. -/
lemma angle (θ₀ : ℝ) : ∃ θ : ℝ → ℝ, θ 0 = θ₀ ∧ ∀ t, HasDerivAt θ (1 - Real.cos (θ t)) t := by
  have lip : LipschitzWith 1 fun u : ℝ => 1 - Real.cos u := by
    refine lipschitzWith_of_nnNorm_deriv_le (by fun_prop) fun u => ?_
    rw [← NNReal.coe_le_coe]
    simpa using Real.abs_sin_le_one u
  exact ⟨ODE.globalSolution _ lip θ₀, ODE.globalSolution_zero _ lip θ₀,
    ODE.hasDerivAt_globalSolution _ lip θ₀⟩

/-- Two solutions for the angle that agree once are equal. -/
lemma angle_unique {θ η : ℝ → ℝ} (h : ∀ t, HasDerivAt θ (1 - Real.cos (θ t)) t)
    (k : ∀ t, HasDerivAt η (1 - Real.cos (η t)) t) {s : ℝ} (e : θ s = η s) : θ = η := by
  have a : IsSol (fun u => 1 - Real.cos u) univ θ univ := fun t _ => ⟨trivial, (h t).hasDerivWithinAt⟩
  have b : IsSol (fun u => 1 - Real.cos u) univ η univ := fun t _ => ⟨trivial, (k t).hasDerivWithinAt⟩
  exact funext fun t => a.eqOn isOpen_univ (ContDiff.contDiffOn (by fun_prop)) b
    isPreconnected_univ (mem_univ s) e (mem_univ t)

/-- The angle `0` stays, and every other angle in `(0, 2π)` increases to `2π`. -/
lemma angle_limit {θ : ℝ → ℝ} (h : ∀ t, HasDerivAt θ (1 - Real.cos (θ t)) t)
    (h0 : 0 < θ 0) (h1 : θ 0 < 2 * Real.pi) : Tendsto θ atTop (𝓝 (2 * Real.pi)) := by
  have cθ : Continuous θ := continuous_iff_continuousAt.2 fun t => (h t).continuousAt
  have mono : Monotone θ := monotone_of_deriv_nonneg (fun t => (h t).differentiableAt) fun t => by
    rw [(h t).deriv]; linarith [Real.cos_le_one (θ t)]
  have below (t) (ht : 0 ≤ t) : θ t < 2 * Real.pi := by
    by_contra! c
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht cθ.continuousOn ⟨h1.le, c⟩
    have := angle_unique h (η := fun _ => 2 * Real.pi)
      (fun t => (hasDerivAt_const t _).congr_deriv (by simp)) hs
    rw [this] at h1; exact lt_irrefl _ h1
  have below' (t) : θ t ≤ 2 * Real.pi := by
    rcases le_total 0 t with ht | ht
    · exact (below t ht).le
    · exact (mono ht).trans h1.le
  have bdd : BddAbove (range θ) := ⟨_, by rintro _ ⟨t, rfl⟩; exact below' t⟩
  obtain ⟨L, hL⟩ : ∃ L, Tendsto θ atTop (𝓝 L) := ⟨_, tendsto_atTop_ciSup mono bdd⟩
  have L0 : 0 < L := h0.trans_le (mono.ge_of_tendsto hL 0)
  have L1 : L ≤ 2 * Real.pi := le_of_tendsto' hL below'
  -- the limit is a zero of `1 - cos`
  have zero : Real.cos L = 1 := by
    by_contra ne
    have c : 0 < 1 - Real.cos L := sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one L) ne)
    obtain ⟨k, hk⟩ : ∃ k, k = (1 - Real.cos L) / 2 := ⟨_, rfl⟩
    have ev : ∀ᶠ t in atTop, k < 1 - Real.cos (θ t) :=
      (((Real.continuous_cos.tendsto L).comp hL).const_sub 1).eventually_const_lt (by linarith)
    obtain ⟨T, hT⟩ := eventually_atTop.1 ev
    have m : MonotoneOn (fun t => θ t - k * t) (Ici T) := by
      have d (t) : HasDerivAt (fun t => θ t - k * t) (1 - Real.cos (θ t) - k * 1) t :=
        (h t).sub ((hasDerivAt_id t).const_mul k)
      refine monotoneOn_of_deriv_nonneg (convex_Ici T)
        (fun t _ => (d t).continuousAt.continuousWithinAt)
        (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(d t).deriv]; linarith [hT t (interior_subset ht)]
    have k0 : 0 < k := by linarith
    let S := T + (2 * Real.pi - θ T + 1) / k
    have TS : T ≤ S := by
      have : 0 ≤ (2 * Real.pi - θ T + 1) / k := div_nonneg (by linarith [below' T]) k0.le
      simp only [S]; linarith
    have a := m self_mem_Ici TS TS
    have e : k * S = k * T + (2 * Real.pi - θ T + 1) := by simp only [S]; field_simp
    simp only at a
    linarith [below' S]
  have : L = 2 * Real.pi := by
    by_contra ne
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (lt_of_le_of_ne L1 ne)).1 zero
    exact L0.ne' this
  rwa [this] at hL

/-- The radius: the solution of `r' = r (1 - r)`. -/
def radius (r₀ t : ℝ) : ℝ := (1 + (r₀⁻¹ - 1) * Real.exp (-t))⁻¹

lemma radius_den {r₀ : ℝ} (h : 0 < r₀) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 + (r₀⁻¹ - 1) * Real.exp (-t) := by
  have a := Real.exp_pos (-t)
  have b : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have c := inv_pos.2 h
  nlinarith [mul_pos c a]

lemma radius_deriv {r₀ : ℝ} (h : 0 < r₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (radius r₀) (radius r₀ t * (1 - radius r₀ t)) t := by
  have d := (radius_den h ht).ne'
  have := (((hasDerivAt_id t).neg.exp.const_mul (r₀⁻¹ - 1)).const_add 1).inv d
  refine this.congr_deriv ?_
  simp only [radius, Pi.neg_apply, id]
  generalize r₀⁻¹ - 1 = k at d ⊢
  field_simp
  ring

lemma radius_limit (r₀ : ℝ) : Tendsto (radius r₀) atTop (𝓝 1) := by
  have e : Tendsto (fun t => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have := ((e.const_mul (r₀⁻¹ - 1)).const_add 1).inv₀ (by simp)
  simpa using! this

/-- The two equations in polar coordinates give a solution of the plane system. -/
lemma polar {r₀ : ℝ} (h : 0 < r₀) {θ : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (1 - Real.cos (θ t)) t) :
    IsSol field {0}ᶜ (fun t => (radius r₀ t : ℂ) * exp (θ t * I)) (Ici 0) := by
  intro t ht
  have r0 : 0 < radius r₀ t := inv_pos.2 (radius_den h ht)
  have n : ‖(radius r₀ t : ℂ) * exp (θ t * I)‖ = radius r₀ t := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg r0.le]
  have re : ((radius r₀ t : ℂ) * exp (θ t * I)).re = radius r₀ t * Real.cos (θ t) := by
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  refine ⟨by simpa using r0.ne', HasDerivAt.hasDerivWithinAt ?_⟩
  refine ((radius_deriv h ht).ofReal_comp.mul ((hθ t).ofReal_comp.mul_const I).cexp).congr_deriv ?_
  rw [field, n, re, mul_div_cancel_left₀ _ r0.ne']
  push_cast; ring

/-- Every solution is obtained in this way, with a start of the angle in `[0, 2π)`. -/
lemma all_solutions {w : ℂ} (hw : w ≠ 0) : ∃ θ : ℝ → ℝ,
    (∀ t, HasDerivAt θ (1 - Real.cos (θ t)) t) ∧ 0 ≤ θ 0 ∧ θ 0 < 2 * Real.pi ∧
      (radius ‖w‖ 0 : ℂ) * exp (θ 0 * I) = w := by
  have r0 := norm_pos_iff.2 hw
  obtain ⟨θ₀, h0, h1, e⟩ : ∃ θ₀ : ℝ, 0 ≤ θ₀ ∧ θ₀ < 2 * Real.pi ∧ (‖w‖ : ℂ) * exp (θ₀ * I) = w := by
    rcases le_or_gt 0 w.arg with h | h
    · exact ⟨w.arg, h, (arg_le_pi w).trans_lt (by linarith [Real.pi_pos]), norm_mul_exp_arg_mul_I w⟩
    · refine ⟨w.arg + 2 * Real.pi, by linarith [neg_pi_lt_arg w, Real.pi_pos], by linarith, ?_⟩
      push_cast
      rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one, norm_mul_exp_arg_mul_I]
  obtain ⟨θ, t0, ht⟩ := angle θ₀
  refine ⟨θ, ht, t0 ▸ h0, t0 ▸ h1, ?_⟩
  rw [t0, show radius ‖w‖ 0 = ‖w‖ by simp [radius], e]

/-- All solutions exist for all `t ≥ 0`, and they tend to `1`. -/
lemma attracted :
    (∀ w ∈ ({0}ᶜ : Set ℂ), ∃ z, IsSol field {0}ᶜ z (Ici 0) ∧ z 0 = w) ∧
    ∀ z, IsSol field {0}ᶜ z (Ici 0) → Tendsto z atTop (𝓝 1) := by
  refine ⟨fun w hw => ?_, fun z hz => ?_⟩
  · obtain ⟨θ, ht, -, -, e⟩ := all_solutions hw
    exact ⟨_, polar (norm_pos_iff.2 hw) ht, e⟩
  · have hw : z 0 ≠ 0 := (hz 0 self_mem_Ici).1
    obtain ⟨θ, ht, h0, h1, e⟩ := all_solutions hw
    have lim : Tendsto (fun t => exp (θ t * I)) atTop (𝓝 1) := by
      have c : Continuous fun u : ℝ => exp (u * I) := by fun_prop
      rcases h0.eq_or_lt with h | h
      · have : θ = fun _ => 0 := angle_unique ht (s := 0)
          (fun t => (hasDerivAt_const t _).congr_deriv (by simp)) h.symm
        rw [this]; simp
      · have := (c.tendsto (2 * Real.pi)).comp (angle_limit ht h h1)
        simpa [Function.comp_def] using this
    have r := (continuous_ofReal.tendsto 1).comp (radius_limit ‖z 0‖)
    have := r.mul lim
    rw [ofReal_one, one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t t0
    exact ((polar (norm_pos_iff.2 hw) ht).eqOn isOpen_compl_singleton smooth hz isPreconnected_Ici
      self_mem_Ici e t0)

/-- Solutions that start on the unit circle close to `1` pass through `-1`. -/
lemma not_stable : ¬Stable field {0}ᶜ 1 := by
  rintro ⟨-, st⟩
  obtain ⟨δ, d0, hδ⟩ := st 2 two_pos
  have near : ∀ᶠ u : ℝ in 𝓝 0, ‖exp (u * I) - 1‖ < δ := by
    have h : Continuous fun u : ℝ => ‖exp (u * I) - 1‖ := by fun_prop
    have := h.tendsto 0
    simp only [ofReal_zero, zero_mul, exp_zero, sub_self, norm_zero] at this
    exact this.eventually_lt_const d0
  obtain ⟨η, e0, hη⟩ := Metric.eventually_nhds_iff.1 near
  let u := min (η / 2) (Real.pi / 2)
  have u0 : 0 < u := lt_min (by linarith) (by linarith [Real.pi_pos])
  have u1 : u < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hu := hη (y := u) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos u0]; exact (min_le_left _ _).trans_lt (by linarith))
  obtain ⟨θ, t0, ht⟩ := angle u
  have sol := polar one_pos ht
  have r1 (t) : radius 1 t = 1 := by simp [radius]
  simp only [r1, ofReal_one, one_mul] at sol
  obtain ⟨z, hz, z0, hz2⟩ := hδ (exp (u * I)) (exp_ne_zero _) hu
  have cθ : Continuous θ := continuous_iff_continuousAt.2 fun t => (ht t).continuousAt
  have big := (angle_limit ht (t0 ▸ u0) (t0 ▸ u1.trans (by linarith [Real.pi_pos]))).eventually_const_lt
    (show Real.pi < 2 * Real.pi by linarith [Real.pi_pos])
  obtain ⟨T, hT, T0⟩ := (big.and (eventually_ge_atTop 0)).exists
  obtain ⟨t, htT, et⟩ := intermediate_value_Icc T0 cθ.continuousOn ⟨t0 ▸ u1.le, hT.le⟩
  have := hz2 t htT.1
  rw [hz.eqOn isOpen_compl_singleton smooth sol isPreconnected_Ici self_mem_Ici
    (by rw [z0, t0]) htT.1] at this
  simp only [et, exp_pi_mul_I] at this
  norm_num at this

/-- The part "What is true": uniform attraction near `p` gives stability. -/
lemma uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContDiffOn ℝ 1 f U) {p : E} (hp : p ∈ U)
    (fp : f p = 0) {R : ℝ} (hR : 0 < R)
    (ex : ∀ w ∈ closedBall p R, ∃ x, IsSol f U x (Ici 0) ∧ x 0 = w)
    (att : ∀ ε > 0, ∃ τ, ∀ x, IsSol f U x (Ici 0) → x 0 ∈ closedBall p R →
      ∀ t, 0 ≤ t → τ ≤ t → ‖x t - p‖ < ε) : Stable f U p := by
  refine ⟨⟨hp, fp⟩, fun ε e0 => ?_⟩
  obtain ⟨τ, hτ⟩ := att ε e0
  let T := max τ 0
  have T0 : 0 ≤ T := le_max_right _ _
  have c : IsSol f U (fun _ => p) (Icc 0 T) := fun t _ =>
    ⟨hp, by rw [fp]; exact hasDerivWithinAt_const _ _ _⟩
  obtain ⟨δ, d0, hδ⟩ := c.nearby hU hf ⟨le_rfl, T0⟩ e0
  refine ⟨min δ R, lt_min d0 hR, fun y _ hy => ?_⟩
  have yB : y ∈ closedBall p R := mem_closedBall_iff_norm.2 (hy.le.trans (min_le_right _ _))
  obtain ⟨x, hx, x0⟩ := ex y yB
  refine ⟨x, hx, x0, fun t ht => ?_⟩
  rcases le_total T t with h | h
  · exact hτ x hx (x0 ▸ yB) t ht ((le_max_left _ _).trans h)
  · obtain ⟨z, hz, z0, close⟩ := hδ y (by rw [dist_eq_norm]; exact hy.trans_le (min_le_left _ _))
    have := close t ⟨ht, h⟩
    rwa [← (hx.mono Icc_subset_Ici_self).eqOn hU hf hz isPreconnected_Icc ⟨le_rfl, T0⟩
      (x0.trans z0.symm) ⟨ht, h⟩, dist_eq_norm] at this

/-- ana.plane-flows.false-attracting.witness. The plane is `ℂ`. The field is given in the
coordinates `x, y`; all solutions exist and tend to `1`, but `1` is not stable. The last part is the
true statement for uniform attraction, in every dimension. -/
theorem witness :
    (IsOpen ({0}ᶜ : Set ℂ) ∧ ContDiffOn ℝ 1 field {0}ᶜ ∧ (1:ℂ) ∈ ({0}ᶜ : Set ℂ) ∧ field 1 = 0 ∧
      (∀ x y : ℝ, field ⟨x, y⟩ =
        ⟨(1 - √(x ^ 2 + y ^ 2)) * x - (1 - x / √(x ^ 2 + y ^ 2)) * y,
          (1 - √(x ^ 2 + y ^ 2)) * y + (1 - x / √(x ^ 2 + y ^ 2)) * x⟩) ∧
      (∀ w ∈ ({0}ᶜ : Set ℂ), ∃ z, IsSol field {0}ᶜ z (Ici 0) ∧ z 0 = w) ∧
      (∀ z, IsSol field {0}ᶜ z (Ici 0) → Tendsto z atTop (𝓝 1)) ∧
      ¬Stable field {0}ᶜ 1) ∧
    ∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
      (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)),
      IsOpen U → ContDiffOn ℝ 1 f U → f p = 0 → (∃ R > 0, closedBall p R ⊆ U ∧
        (∀ w ∈ closedBall p R, ∃ x, IsSol f U x (Ici 0) ∧ x 0 = w) ∧
        ∀ ε > 0, ∃ τ, ∀ x, IsSol f U x (Ici 0) → x 0 ∈ closedBall p R →
          ∀ t, 0 ≤ t → τ ≤ t → ‖x t - p‖ < ε) → Stable f U p :=
  ⟨⟨isOpen_compl_singleton, smooth, by simp, by simp [field], field_coord, attracted.1,
    attracted.2, not_stable⟩, fun _ _ _ _ hU hf fp ⟨_, hR, sub, ex, att⟩ =>
      uniform hU hf (sub (mem_closedBall_self hR.le)) fp hR ex att⟩
end
end Arche.Lessons.PlaneFlows.FalseAttracting
