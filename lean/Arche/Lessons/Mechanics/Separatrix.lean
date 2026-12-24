import Arche.Lessons.Mechanics.Global
import Arche.Lessons.Mechanics.Tanh
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
The pendulum `φ'' = -sin φ` that starts at the lowest position with the speed `w`: the motion for
`w = 2`, and the time for a full turn for `w > 2`.
-/

open Set Filter Topology Real MeasureTheory

namespace Arche.Lessons.Mechanics.Separatrix

open Global Solutions

/-- `φ` is the motion with `φ(0) = 0` and `φ'(0) = w`, and `ψ` is its speed. -/
structure Motion (w : ℝ) (φ ψ : ℝ → ℝ) : Prop where
  dφ : ∀ t, HasDerivAt φ (ψ t) t
  dψ : ∀ t, HasDerivAt ψ (-sin (φ t)) t
  start : φ 0 = 0
  speed : ψ 0 = w

/-- The pendulum as an equation of first order. -/
noncomputable def field (y : ℝ × ℝ) : ℝ × ℝ := (y.2, -sin y.1)

lemma field_contDiff : ContDiff ℝ 1 field := by
  unfold field
  fun_prop

variable {w : ℝ} {φ ψ : ℝ → ℝ}

lemma Motion.pair (h : Motion w φ ψ) (t : ℝ) :
    HasDerivAt (fun s => (φ s, ψ s)) (field (φ t, ψ t)) t := (h.dφ t).prodMk (h.dψ t)

/-- The motion is unique. -/
lemma Motion.unique {φ' ψ' : ℝ → ℝ} (h : Motion w φ ψ) (h' : Motion w φ' ψ') : φ' = φ := by
  have := unique_global field_contDiff h.pair h'.pair (by simp [h.start, h'.start, h.speed, h'.speed])
  funext t
  exact congrArg Prod.fst (congrFun this t)

/-! ### Step 1: the energy -/

lemma half (u : ℝ) : 2 * cos u = 2 - 4 * sin (u / 2) ^ 2 := by
  have := cos_sq' (u / 2)
  have e : cos u = 2 * cos (u / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  rw [e, this]
  ring

lemma Motion.energy (h : Motion w φ ψ) (t : ℝ) : ψ t ^ 2 = w ^ 2 - 4 * sin (φ t / 2) ^ 2 := by
  have d : ∀ t, HasDerivAt (fun s => 1 / 2 * ψ s ^ 2 - cos (φ s)) 0 t := fun t => by
    refine ((((h.dψ t).pow 2).const_mul (1 / 2)).sub (h.dφ t).cos).congr_deriv ?_
    push_cast
    ring
  have := constant ordConnected_univ (fun t _ => (d t).hasDerivWithinAt) t (mem_univ t) 0
    (mem_univ 0)
  simp only [h.start, h.speed, cos_zero] at this
  linarith [half (φ t)]

/-- For each `w` there is a motion for all times: the energy bounds the speed. -/
lemma exists_motion (w : ℝ) : ∃ φ ψ, Motion w φ ψ := by
  obtain ⟨y, y0, hy⟩ := exists_global (x := ((0, w) : ℝ × ℝ)) field_contDiff fun T => by
    refine ⟨max (|w| * T) |w|, fun τ hτ z z0 hz => ?_⟩
    -- both directions of time at once: `z' = σ f(z)`
    obtain ⟨σ, hσ, d⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ s ∈ Icc 0 τ,
        HasDerivWithinAt z (σ • field (z s)) (Icc 0 τ) s := by
      rcases hz with hz | hz
      · exact ⟨1, abs_one, fun s hs => by simpa using (hz s hs).2⟩
      · exact ⟨-1, by simp, fun s hs => by simpa using (hz s hs).2⟩
    have d1 : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s => (z s).1) (σ * (z s).2) (Icc 0 τ) s :=
      fun s hs => (d s hs).fst
    have d2 : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s => (z s).2) (σ * -sin (z s).1) (Icc 0 τ) s :=
      fun s hs => (d s hs).snd
    have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.1⟩
    have speed : ∀ s ∈ Icc 0 τ, |(z s).2| ≤ |w| := by
      intro s hs
      have := constant (g := fun s => 1 / 2 * (z s).2 ^ 2 - cos (z s).1) ordConnected_Icc
        (fun t ht => by
          refine ((((d2 t ht).pow 2).const_mul (1 / 2)).sub (d1 t ht).cos).congr_deriv ?_
          push_cast
          ring) s hs 0 h0
      simp only [z0, cos_zero] at this
      exact sq_le_sq.mp (by linarith [cos_le_one (z s).1])
    have place := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |w|) d1
      (fun s hs => by rw [norm_mul, norm_eq_abs, hσ, one_mul]; exact speed s hs) h0
      (right_mem_Icc.mpr hτ.1)
    simp only [z0, sub_zero, norm_eq_abs, abs_of_nonneg hτ.1] at place
    refine max_le_max (place.trans ?_) (speed τ (right_mem_Icc.mpr hτ.1))
    exact mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg w)
  exact ⟨fun t => (y t).1, fun t => (y t).2, fun t => (hy t).fst, fun t => (hy t).snd,
    by simp [y0], by simp [y0]⟩

/-! ### Step 2: the motion for `w = 2` -/

/-- `2 arcsin(tanh t)`. -/
noncomputable def limiting (t : ℝ) : ℝ := 2 * arcsin (tanh t)

lemma cos_half (t : ℝ) : cos (limiting t / 2) = 1 / cosh t := by
  rw [limiting, mul_div_cancel_left₀ _ two_ne_zero, cos_arcsin, Tanh.one_sub_sq,
    sqrt_sq (by have := cosh_pos t; positivity)]

lemma sin_half (t : ℝ) : sin (limiting t / 2) = tanh t := by
  rw [limiting, mul_div_cancel_left₀ _ two_ne_zero,
    sin_arcsin (neg_one_lt_tanh t).le (tanh_lt_one t).le]

lemma limiting_motion : Motion 2 limiting fun t => 2 / cosh t where
  dφ t := by
    have c := cosh_pos t
    have h := ((hasDerivAt_arcsin (neg_one_lt_tanh t).ne' (tanh_lt_one t).ne).comp t
      (Tanh.hasDerivAt t)).const_mul 2
    refine h.congr_deriv ?_
    rw [Tanh.one_sub_sq, sqrt_sq (by positivity)]
    field_simp
  dψ t := by
    have c := cosh_pos t
    refine ((hasDerivAt_cosh t).fun_inv c.ne').const_mul 2 |>.congr_deriv ?_
    have e : sin (limiting t) = 2 * sin (limiting t / 2) * cos (limiting t / 2) := by
      rw [← sin_two_mul]
      ring_nf
    rw [e, sin_half, cos_half, tanh_eq_sinh_div_cosh]
    field_simp
  start := by simp [limiting]
  speed := by simp

lemma limiting_lt (t : ℝ) : limiting t < π := by
  have := arcsin_lt_pi_div_two.mpr (tanh_lt_one t)
  rw [limiting]
  linarith

lemma limiting_tendsto : Tendsto limiting atTop (𝓝 π) := by
  have h := ((continuous_arcsin.tendsto 1).comp Tanh.tendsto_atTop).const_mul 2
  rwa [arcsin_one, mul_div_cancel₀ _ two_ne_zero] at h

/-! ### Step 3: full turns -/

/-- `1/√(w² - 4 sin²(u/2))`. -/
noncomputable def integrand (w u : ℝ) : ℝ := 1 / √(w ^ 2 - 4 * sin (u / 2) ^ 2)

/-- The time `T(w)` for a full turn. -/
noncomputable def turn (w : ℝ) : ℝ := ∫ u in (0 : ℝ)..2 * π, integrand w u

lemma radicand_pos (hw : 2 < w) (u : ℝ) : 0 < w ^ 2 - 4 * sin (u / 2) ^ 2 := by
  nlinarith [sin_sq_le_one (u / 2)]

lemma integrand_continuous (hw : 2 < w) : Continuous (integrand w) :=
  continuous_const.div (by fun_prop) fun u => (sqrt_pos.mpr (radicand_pos hw u)).ne'

lemma integrand_nonneg (w u : ℝ) : 0 ≤ integrand w u := by unfold integrand; positivity

/-- For `w > 2` the speed is positive and at least `√(w² - 4)`. -/
lemma Motion.speed_ge (h : Motion w φ ψ) (hw : 2 < w) (t : ℝ) :
    0 < √(w ^ 2 - 4) ∧ √(w ^ 2 - 4) ≤ ψ t ∧ ψ t = √(w ^ 2 - 4 * sin (φ t / 2) ^ 2) := by
  have pos : 0 < ψ t := by
    refine keeps_sign ordConnected_univ
      (fun s _ => (h.dψ s).continuousAt.continuousWithinAt) (fun s _ e => ?_) (mem_univ 0)
      (by rw [h.speed]; linarith) t (mem_univ t)
    have := h.energy s
    rw [e] at this
    linarith [radicand_pos hw (φ s)]
  refine ⟨sqrt_pos.mpr (by nlinarith), ?_, ?_⟩
  · rw [sqrt_le_left pos.le, h.energy]
    linarith [sin_sq_le_one (φ t / 2)]
  · rw [← h.energy, sqrt_sq pos.le]

/-- The time is the integral of `1/φ'` over `φ`. -/
lemma Motion.time (h : Motion w φ ψ) (hw : 2 < w) (t : ℝ) :
    ∫ u in (0 : ℝ)..φ t, integrand w u = t := by
  have d : ∀ t, HasDerivAt (fun s => (∫ u in (0 : ℝ)..φ s, integrand w u) - s) 0 t := fun t => by
    have c := integrand_continuous hw
    have i := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 (φ t))
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt).comp t (h.dφ t)
    refine (i.sub (hasDerivAt_id' t)).congr_deriv ?_
    obtain ⟨p, q, e⟩ := h.speed_ge hw t
    rw [integrand, ← e, one_div, inv_mul_cancel₀ (p.trans_le q).ne', sub_self]
  have := constant ordConnected_univ (fun t _ => (d t).hasDerivWithinAt) t (mem_univ t) 0
    (mem_univ 0)
  simpa [h.start, sub_eq_zero] using this

/-- The motion reaches `2π`. -/
lemma Motion.reaches (h : Motion w φ ψ) (hw : 2 < w) : ∃ t, φ t = 2 * π := by
  have p := (h.speed_ge hw 0).1
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun t => (h.dφ t).continuousAt
  let s := 2 * π / √(w ^ 2 - 4)
  have hs : 0 ≤ s := by positivity
  have grow : 2 * π ≤ φ s := by
    have := (convex_Icc 0 s).mul_sub_le_image_sub_of_le_deriv (f := φ) (C := √(w ^ 2 - 4))
      cφ.continuousOn (fun t _ => (h.dφ t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(h.dφ t).deriv]; exact (h.speed_ge hw t).2.1) 0 (left_mem_Icc.mpr hs) s
      (right_mem_Icc.mpr hs) hs
    rw [h.start, sub_zero, sub_zero, mul_div_cancel₀ _ p.ne'] at this
    exact this
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hs cφ.continuousOn
    (show 2 * π ∈ Icc (φ 0) (φ s) from ⟨by rw [h.start]; positivity, grow⟩)
  exact ⟨t, ht⟩

/-- For `w` closer to 2 the integrand is larger. -/
lemma integrand_anti {w w' : ℝ} (hw : 2 < w) (h : w ≤ w') (u : ℝ) :
    integrand w' u ≤ integrand w u := by
  have := radicand_pos hw u
  unfold integrand
  gcongr

/-- `1/(2|cos(u/2)|)`, the limit of the integrands, is at least `1/|u - π|`. -/
lemma limit_ge (u : ℝ) : |(u - π)⁻¹| ≤ 1 / √(2 ^ 2 - 4 * sin (u / 2) ^ 2) ∨ cos (u / 2) = 0 := by
  by_cases hc : cos (u / 2) = 0
  · exact Or.inr hc
  left
  have e : (2 : ℝ) ^ 2 - 4 * sin (u / 2) ^ 2 = (2 * cos (u / 2)) ^ 2 := by
    rw [sin_sq]
    ring
  rw [e, sqrt_sq_eq_abs, abs_inv, ← one_div]
  have : |2 * cos (u / 2)| ≤ |u - π| := by
    have s : cos (u / 2) = -sin ((u - π) / 2) := by
      rw [sub_div, sin_sub_pi_div_two, neg_neg]
    rw [s, abs_mul, abs_neg, abs_two]
    have := abs_sin_le_abs (x := (u - π) / 2)
    rw [abs_div, abs_two] at this
    linarith
  exact one_div_le_one_div_of_le (abs_pos.mpr (mul_ne_zero two_ne_zero hc)) this

/-- `T(w) → ∞` for `w → 2` from above, by monotone convergence. -/
lemma turn_tendsto : Tendsto turn (𝓝[>] 2) atTop := by
  have two_pi : (0 : ℝ) ≤ 2 * π := by positivity
  let w : ℕ → ℝ := fun n => 2 + 1 / (n + 1)
  have hw : ∀ n, 2 < w n := fun n => by
    simp only [w]
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith
  have anti : Antitone w := fun m n h => by
    simp only [w]
    gcongr
  have lim : Tendsto w atTop (𝓝 2) := by
    simpa [w] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 2
  let μ := volume.restrict (Ioc 0 (2 * π))
  -- the limit function
  let F : ℝ → ℝ := fun u => 1 / √(2 ^ 2 - 4 * sin (u / 2) ^ 2)
  have nz : ∀ᵐ u ∂μ, u ≠ π ∧ cos (u / 2) ≠ 0 := by
    have a : ∀ᵐ u ∂μ, u ≠ π := ae_restrict_of_ae (Measure.ae_ne volume π)
    filter_upwards [a, ae_restrict_mem measurableSet_Ioc] with u hu mem
    refine ⟨hu, fun hc => hu ?_⟩
    have := injOn_cos ⟨by linarith [mem.1], by linarith [mem.2]⟩
      ⟨by positivity, by linarith [pi_pos]⟩ (hc.trans cos_pi_div_two.symm)
    linarith
  -- its integral is infinite
  have inf : ∫⁻ u, ENNReal.ofReal (F u) ∂μ = ⊤ := by
    by_contra fin
    have mF : Measurable F := by fun_prop
    have int : Integrable F μ := by
      refine ⟨mF.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => by simp only [F]; positivity)]
      exact lt_top_iff_ne_top.mpr fin
    have bad : IntervalIntegrable (fun u => (u - π)⁻¹) volume 0 (2 * π) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi]
      refine int.mono' (by fun_prop) ?_
      filter_upwards [nz] with u hu
      exact (limit_ge u).resolve_right hu.2
    rcases intervalIntegrable_sub_inv_iff.mp bad with e | e
    · linarith [pi_pos]
    · refine e ?_
      rw [uIcc_of_le two_pi]
      constructor <;> linarith [pi_pos]
  -- monotone convergence
  have conv : Tendsto (fun n => ∫⁻ u, ENNReal.ofReal (integrand (w n) u) ∂μ) atTop (𝓝 ⊤) := by
    rw [← inf]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (integrand_continuous (hw n)).measurable.ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun u m n h => ENNReal.ofReal_le_ofReal (integrand_anti (hw n) (anti h) u)) ?_
    filter_upwards [nz] with u hu
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    refine Tendsto.div tendsto_const_nhds
      ((continuous_sqrt.tendsto _).comp ((lim.pow 2).sub_const _)) (sqrt_ne_zero'.mpr ?_)
    have := sq_pos_of_ne_zero hu.2
    rw [cos_sq'] at this
    linarith
  have eq : ∀ n, ∫⁻ u, ENNReal.ofReal (integrand (w n) u) ∂μ = ENNReal.ofReal (turn (w n)) := by
    intro n
    rw [turn, intervalIntegral.integral_of_le two_pi, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi).mp
        ((integrand_continuous (hw n)).intervalIntegrable _ _))
      (ae_of_all _ fun u => integrand_nonneg _ u)]
  simp only [eq] at conv
  -- `T` decreases, so the sequence `w n` is enough
  rw [tendsto_atTop]
  intro M
  obtain ⟨n, hn⟩ := (conv.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := M)))).exists
  have hn' : M ≤ turn (w n) := by
    by_contra! c
    exact absurd hn (not_lt.mpr (ENNReal.ofReal_le_ofReal c.le))
  filter_upwards [Ioo_mem_nhdsGT (hw n)] with v hv
  exact hn'.trans (intervalIntegral.integral_mono_on two_pi
    ((integrand_continuous (hw n)).intervalIntegrable _ _)
    ((integrand_continuous hv.1).intervalIntegrable _ _)
    fun u _ => integrand_anti hv.1 hv.2.le u)

/-- x.geo.mechanics.separatrix.solution. -/
theorem solution :
    -- for each `w` there is exactly one motion, and its speed is given by the energy
    (∀ w, (∃ φ ψ, Motion w φ ψ) ∧ ∀ φ ψ φ' ψ', Motion w φ ψ → Motion w φ' ψ' → φ = φ') ∧
    (∀ w φ ψ, Motion w φ ψ → ∀ t, ψ t ^ 2 = w ^ 2 - 4 * sin (φ t / 2) ^ 2) ∧
    -- (a)
    (∀ φ ψ, Motion 2 φ ψ → (∀ t, φ t = 2 * arcsin (tanh t)) ∧ (∀ t, φ t < π) ∧
      Tendsto φ atTop (𝓝 π)) ∧
    -- (b)
    (∀ w φ ψ, 2 < w → Motion w φ ψ → StrictMono φ ∧
      ∀ t, φ t = 2 * π ↔ t = ∫ u in (0 : ℝ)..2 * π, 1 / √(w ^ 2 - 4 * sin (u / 2) ^ 2)) ∧
    Tendsto (fun w => ∫ u in (0 : ℝ)..2 * π, 1 / √(w ^ 2 - 4 * sin (u / 2) ^ 2)) (𝓝[>] 2) atTop := by
  refine ⟨fun w => ⟨exists_motion w, fun φ ψ φ' ψ' h h' => h'.unique h⟩,
    fun w φ ψ h => h.energy, fun φ ψ h => ?_, fun w φ ψ hw h => ⟨?_, fun t => ?_⟩, turn_tendsto⟩
  · obtain rfl := limiting_motion.unique h
    exact ⟨fun t => rfl, limiting_lt, limiting_tendsto⟩
  · refine strictMono_of_deriv_pos fun t => ?_
    rw [(h.dφ t).deriv]
    exact (h.speed_ge hw t).1.trans_le (h.speed_ge hw t).2.1
  · have full : ∀ t, φ t = 2 * π → t = turn w := fun t ht => by
      rw [turn, ← ht]
      exact (h.time hw t).symm
    refine ⟨full t, fun ht => ?_⟩
    obtain ⟨s, hs⟩ := h.reaches hw
    have : t = s := ht.trans (full s hs).symm
    rw [this, hs]

end Arche.Lessons.Mechanics.Separatrix
